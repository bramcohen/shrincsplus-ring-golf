# W19.65 Generate the sectionAt applications from the existing PCs

In Alias29.Images.Sections at 315d20a4c keep the three packed
definitions, the code equalities, the CODE definitions and all
diagnostics. Replace just the consecutive theorem regions invoking
sectionAt. This is incremental on ImageSharing2752, which changes
the expressions for the words themselves.

Use a command in each of the Keygen, Sign and Verify regions with
the image name, word count and ordered list of CODE labels. For
each label read the imported PC declaration and its literal address.
Check that the first address is 4096 and append the sentinel
4096+4·count. Require strictly increasing word-aligned addresses
and a sentinel below 2^64. For each adjacent pair p,p' emit the
same theorem name, with offset o = (p−4096)/4 and length n = (p'−p)/4.
For instance the first two Keygen addresses are 4096 and 4232,
so the first application has o = 0 and n = 34.

The conditions imply p = 4096+4o and o+n = (p'−4096)/4 ≤ count.
The half-open intervals cover exactly the word indices 0 through
count−1 by adjacency. Treat each image separately even where labels
repeat. Generate an application of sectionAt to the original image,
PC, packed word, count, o, n, and CODE constant. Supply the existing
image code equality, reflexivity at the PC, two decisions for the
bounds and the kernel decision for slice equality. In particular the
generator does not supply a trusted assertion about the instructions.
All equalities are checked at the actual label and in the actual image.
Emit the existing public names and keep the final axiom prints.

Run python3 -I -B docs/reduction/scripts/ReaderSectionForms2752.py.
From the PC declarations and image lengths the pilot reconstructs
31 Keygen, 58 Sign and 30 Verify theorems byte for byte. It also
checks each slice against its CODE word, covering all 82 labels.
The three regions total 30775 B with combined SHA256
39e03e92ee04e50b23f051660790ec8340e9ac8b62e7040992f664156dcc8859.
Reserve 1764 B for labels and 15011 B for the command, invocations,
name shortening and spacing overlap. Model −14000 B, +3 CPU s at
about 25 ms per theorem, 0 μG. Count no literal or import bytes.
Verify combined minified source and compare kernel time, memory
and printed axioms after the word-sharing edit.
