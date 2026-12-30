# Resident owner directories

At each root child, read the directory base from offset 8 of its frame.
A resident directory consists of the 128 chains, the active labels and
a bounded entry tree for each stored pointer. The directory itself lives
above the frame region. A scan preserves the frame's base word, and
the fixed owner region preserves the entry trees. Thus each directory
survives through the next boundary without rebuilding it.

For a child return the selected record supplies the current path.
The other directory supplies exactly the remaining partner paths and
the tagged group. This is independent of which child was selected.
