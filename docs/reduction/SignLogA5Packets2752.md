# A5 lower heap packet permissions

Use 2a90ec48e and the names of SignLogInstalledGridA5Statements2752 §1
at 08998e5983. In LogHeap.Logical.Traverse the exact statement is

```lean
theorem phaseAllowed (p : Place) (l : Layer) (I : Inputs) (h : Hash)
    (c : Config) (s : MachineState)
    (tree : I.tree.toNat = treeNumber p l)
    (real : PhaseReal l I (RootHit l I) c s) :
    heapAllowed p l (queries l I h c)
```

Put d = 2,1,0 for HT2,HT1,HT0. Reduce all three producers to a
single condition on the low 16 bits of word zero, namely 4096d+256k
for k in {1,9,2}. Word one must be I.tree. For mkQuery with one
block, query_word supplies both words. Taking low byte, kind
nibble and layer nibble gives respectively 0,k,d. Apply
Packets.top_permitted, suffix_permitted or branch_permitted from
SignLogPacketClass2752 using tree. This also checks the non-frame
condition, and needs no bound on any remaining word.

A shift by n ≥ 16 gives zero in each bit indexed below 16. Therefore
OR with such a shift on either side preserves the residue modulo
65536. In the tip case TipAt.of_case gives count l / 2 ≤ H.active,
so header takes the leaf arm. Remove the shifted leaf index, nonce
and three high limbs. The remaining word is 256+4096d. The extra
call, when present, uses ((x << 24) >> 24) + 2048 on 64-bit words,
so its residue is 2304+4096d. Neither truncation affects the residue.
The actual reply only affects later words. For a matched phase
MatchAt.join selects the inner arm. Remove the shifted index and
level to leave 512+4096d. The four other phase lists are empty.

The proof is per occurrence. It does not suppose a single visit to
a PC or equality of unrelated heaps.
