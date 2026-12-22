# Outside triple tables

Run `timeout 180 python3 -B generators/outside/generate.py OUT` from the checkout.
The driver verifies all 14 modules against `data/Uniform2754OutsideTriple.sha256`
before copying any files. Only the Python standard library is needed (3.10+).

The templates contain the original definitions and proof scripts with table
rows removed. The generator fills those rows using integer recurrences.
The dense, whole and overlap tables charge full scale for unreachable states.
The future and exception tables fill all admissible states.

Two certificate inputs from the original tables are in `data/outside`.
Each line of width.txt gives boundAt and baseWidth for the corresponding
zero-based load. Each line of classes.txt lists the representatives for
one bucket, followed by a colon and a digit per predecessor giving its
zero-based class. Lean checks the resulting proposals in the consuming proofs.
