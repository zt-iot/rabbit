# Capture the enclosing location before nested command patterns shadow c.
/; source : Index.t/i\
  ; origin : Location.t; parts : edge list
/^let rec graph_cmd /a\
  let origin = c.loc in
/^and graph_application /a\
  let origin = app.loc in
/^let rec graph_cmd /,/^let check_edges /s/; source =/; origin; parts = []; source =/
/^let graph_files_and_vars/,/^type proc =/s/; source =/; origin = loc; parts = []; source =/
s/; source *= e1.source/; origin = e1.origin; parts = [e1; e2]; source = e1.source/
