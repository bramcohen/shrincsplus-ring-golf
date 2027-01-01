# Separate the three High Boundary checks

The historical Linux process peaked at 12.7083 GiB with the same
source as the integration base. Split it at the existing proof
boundaries. Move the definitions and boundaryEq to one core.
Check width16, width32 and width64 in three separate files under
the original options and namespace. Each proof refers directly to
the core. None refers to an earlier width proof. The original
module imports the three check files and retains WideMiddle and
finalWide. Its fin_cases proof uses the same three width lemmas
with the same names and types.

Measure the four new processes and the assembly. Each check still
reduces its original closed inequality. A failing check in
isolation would require a smaller certificate for boundary.
