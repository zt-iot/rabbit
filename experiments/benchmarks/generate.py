#!/usr/bin/env python3
"""Generate the benchmark family of Rabbit models.

Each model is a client-server system.  The client repeatedly creates a fresh
value, optionally passes it through local structures and the file system, and
transmits it to the server.  Starting from a base model, one dimension varies at
a time:

  loops    depth of nested `repeat` loops around the transmission  (0..3)
  structs  structures allocated, fetched and deleted per iteration (0..)
  file     file access per iteration: none, read, readwrite
  chan     channel interaction: oneway, reqresp (two channels), rpc

The models load the syscalls in rabbit/bench_lib.rab.
Usage: python3 generate.py   (writes the models to rabbit/)
"""

from pathlib import Path

BASE = dict(loops=1, structs=0, file="none", chan="oneway")

MODELS = (
    [BASE]
    + [dict(BASE, loops=n) for n in (0, 2, 3)]
    + [dict(BASE, structs=n) for n in (1, 2, 4)]
    + [dict(BASE, file=f) for f in ("read", "readwrite")]
    + [dict(BASE, chan=c) for c in ("reqresp", "rpc")]
    # combined points
    + [dict(loops=2, structs=2, file="read", chan="reqresp"),
       dict(loops=3, structs=4, file="readwrite", chan="rpc")]
)


def name(p):
    return f"loops{p['loops']}.structs{p['structs']}.file-{p['file']}.chan-{p['chan']}"


def indent(lines, n=2):
    return [" " * n + l if l else l for l in lines]


def seq(cmds):
    """Join a list of commands (each a list of lines) with `;`."""
    out = []
    for i, c in enumerate(cmds):
        c = list(c)
        if i < len(cmds) - 1:
            c[-1] += ";"
        out += c
    return out


def block(steps):
    """Build a command from a flat list of steps.  A step ending in ` in` is a
    binder (`new`, `let`, `var`) that scopes over all later steps; any other
    step is a command sequenced with `;`."""
    if not steps:
        return []
    first, rest = steps[0], steps[1:]
    if first.endswith(" in"):
        return [first] + block(rest)
    return seq([[first], block(rest)]) if rest else [first]


def client_body(p):
    """One iteration of the client, as a flat list of steps."""
    # Variable names avoid all-hex names such as `b` or `fd`: the lexer reads
    # `b.B...` as a floating-point literal.
    steps = ["new m0 in"]
    # Structures: pass the value through `structs` cells in sequence.
    for i in range(1, p["structs"] + 1):
        steps += [f"new st{i} = Cell{i}(m{i-1}) in",
                  f"let m{i} = st{i}.Cell{i} in"]
    steps += [f"delete st{i}.Cell{i}" for i in range(1, p["structs"] + 1)]
    v = f"m{p['structs']}"

    if p["file"] in ("read", "readwrite"):
        steps += ['var handle = fopen("/data") in',
                  "var old = fread(handle) in",
                  "_ := fclose(handle)"]
    if p["file"] == "readwrite":
        steps += [f'_ := fwrite("/data", {v})']

    steps += [f"event [::Sent({v})]"]
    if p["chan"] == "oneway":
        steps += [f"_ := send(ch_req, {v})"]
    elif p["chan"] == "reqresp":
        steps += [f"_ := send(ch_req, {v})",
                  "var r = recv(ch_resp) in",
                  "event [::Acked(r)]"]
    elif p["chan"] == "rpc":
        steps += [f'var r = invoke_rpc(conn, "echo", {v}, {v}) in',
                  "event [::Acked(r)]"]
    return block(steps)


def wrap_loops(body, depth):
    for _ in range(depth):
        body = (["repeat", "| [] ->"] + indent(body, 4)
                + ["until", "| [] -> skip", "end"])
    return body


def client(p):
    main = wrap_loops(client_body(p), p["loops"])
    if p["chan"] == "rpc":
        main = (["var conn = connect_rpc(rpc) in"]
                + seq([main, ["_ := close_rpc(conn)"], ["event [::Finish()]"]]))
    else:
        main = seq([main, ["event [::Finish()]"]])
    params = "rpc : chan_t" if p["chan"] == "rpc" else (
        "ch_req : chan_t, ch_resp : chan_t" if p["chan"] == "reqresp" else "ch_req : chan_t")
    files = ['  file "/data" : data_t = "init"'] if p["file"] != "none" else []
    return ([f"process client({params}) : client_t {{"] + files
            + ["  main {"] + indent(main, 4) + ["  }", "}"])


def server(p):
    if p["chan"] == "rpc":
        main = seq([["_ := accept_rpc(rpc)"],
                    ["repeat",
                     "| [rpc::invoke(fname, w, w2)] ->",
                     "    event [::Recv(w)];",
                     "    put [rpc::Returned(w)]",
                     "until",
                     "| [rpc::exit()] -> skip",
                     "end"]])
        params = "rpc : chan_t"
    else:
        it = ["var w = recv(ch_req) in", "event [::Recv(w)]"]
        if p["chan"] == "reqresp":
            it += ["_ := send(ch_resp, w)"]
        it = block(it)
        main = (["repeat", "| [] ->"] + indent(it, 4)
                + ["until", "| [::False()] -> skip", "end"])
        params = "ch_req : chan_t, ch_resp : chan_t" if p["chan"] == "reqresp" else "ch_req : chan_t"
    return ([f"process server({params}) : server_t {{", "  main {"]
            + indent(main, 4) + ["  }", "}"])


def model(p):
    chans = {"oneway": ["ch_req"], "reqresp": ["ch_req", "ch_resp"], "rpc": ["rpc"]}[p["chan"]]
    lines = [
        f"(* Generated by generate.py: loops={p['loops']}, structs={p['structs']}, "
        f"file={p['file']}, chan={p['chan']} *)",
        'load "bench_lib.rab"',
        "",
        "type client_t : process",
        "type server_t : process",
        "type chan_t : channel",
    ]
    if p["file"] != "none":
        lines.append("type data_t : filesys")
    lines.append("")
    if p["chan"] == "rpc":
        lines += ["allow client_t chan_t [connect_rpc, invoke_rpc, close_rpc]",
                  "allow server_t chan_t [accept_rpc]",
                  "allow server_t chan_t [.]"]
    else:
        lines += ["allow client_t chan_t [send, recv]",
                  "allow server_t chan_t [send, recv]"]
    if p["file"] == "read":
        lines.append("allow client_t data_t [fopen]")
    elif p["file"] == "readwrite":
        lines.append("allow client_t data_t [fopen, fwrite]")
    lines.append("")
    lines += [f"channel {c} : chan_t" for c in chans]
    lines.append("")
    lines += client(p) + [""] + server(p) + [""]
    args = ", ".join(chans)
    lines += [
        "system",
        f"  client({args}) | server({args})",
        "requires",
        "[",
        "  lemma Reachable :",
        "    reachable ::Finish(), ::Recv(x) ;",
        "",
        "  lemma Correspondence :",
        "    corresponds ::Recv(x) ~> ::Sent(x)",
        "]",
    ]
    return "\n".join(lines) + "\n"


def main():
    out = Path(__file__).resolve().parent / "rabbit"
    for p in MODELS:
        (out / f"{name(p)}.rab").write_text(model(p))
        print(out / f"{name(p)}.rab")


if __name__ == "__main__":
    main()
