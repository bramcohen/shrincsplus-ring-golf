# Compile the top allowance witnesses one at a time

The historical Linux build of TopAllowanceRows peaked at 12.4421 GiB
with the same source as the integration base. There are 15 existing
witnesses. Each has one data definition and one checked theorem. Put
each pair in its own file with the original declaration text, options
and namespace.

The two child names in each data record identify its only local
dependencies. A named earlier row supplies the data for its sheet
cost. The values long and short refer to fixed shapes from
TopAllowance. Use those edges as imports. All edges point to earlier
rows, so the split preserves every declaration needed by the proof.
The original module imports the complete list. Existing consumers
retain every witness and proof.

Keep the normal generator command working. It emits the per-witness
modules and the original import module from the same data, alongside
the unchanged assembly. Register the new modules and measure all 15
processes. A remaining failure in one witness can be investigated at
the verify and fits recursion with a matched one-witness control.
