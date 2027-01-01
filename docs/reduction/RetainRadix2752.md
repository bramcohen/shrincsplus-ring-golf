# Kernel reduction of sparse batches

The standard list sort preserves weighted value, but the closed test
sorting 64 pairs (i mod 17,1) did not reduce under the kernel checker.
Replace the ordering step by binary partition, starting with the most
significant bit. Partition on the chosen bit, recur on each half with
one fewer bit, then append the results. Stop at the specified depth or
on an empty list. Within each leaf use the same adjacent combination.

The values of the two partitions add to the original value by induction
on the list. Induction on depth now proves exact preservation at every
depth, including depth zero. Each nonempty row participates in at most
one partition per bit. Five bits distinguish the 17 keys in the test.
Only the amount of merging depends on the chosen number of bits.

The scratch checks for n = 64, 256 and 1024 all reduced to 17 output
entries using the same five bits. Combined with the Std proofs these
took 1.07 user seconds, 9.64 wall seconds and 808108032 bytes maximum
resident memory in one local run. These are small tests of reduction,
not estimates for a full layer.
