# Empty bucket exit

The scan call supplies its return link in x1. An empty chain returns
to offset 51 from the seek, with unchanged memory and the old step
in x13. Four instructions increment the step, clear the saved cursor
and return to the seek. The only changed doubleword lies at the root
plus 24 bytes. The scan call can also overwrite x1, so the register
frame includes that register in addition to the seek scratch set.

The complete empty exit costs at most 18 traversal instructions.
The check decodes the return jump and verifies the four-word block
at every height. The step register is carried through the live reload
so that a final empty scan can use this exit.
