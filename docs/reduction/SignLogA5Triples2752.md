# The same builder supplies both the trace and the nine input words

For a comparison of two installed tree entries, use these declarations
in Retry.A5. In Shared the same logical input I can be used for either
state. Only live indices are constrained.

```lean
structure Builder (h : Hash) (l : Layer) (s t : MachineState) (qs : List Query) : Prop where
  path : ∃ i, Prefix image h (stop l) s t (4+i) ∧
    TracePrefix h (stop l) s t (4+i) qs ∧ i ≤ leafSteps l
  length : qs.length = LowerLeaf.All.blocks l
  cut : ∃ u, LowerFrames.Leaf l (resultPC l) s u ∧ Leaf.Built l h u t
  resumePC : t.pc = LowerFrames.resumePC l
  stack : t.getReg .x2 = 0x18d0
  link : t.getMem 0xb2000 = resultPC l
  tree : t.getMem 0xb2008 = s.getReg .x11

def Shared (l : Layer) (I : Inputs) (t : MachineState) : Prop :=
  t.getMem 0xb2008 = I.tree ∧
  (∀ f, f < leaves l → ∀ k, k < 9 → t.getMem (source f k) = I.triple f k) ∧
  ∀ f, f < leaves l → ∀ k ∈ [2,5,8], (I.triple f k).toNat < 2

theorem builders (a : Addr) (h : Hash) (pc : s.pc = treePC l) (pc' : v.pc = treePC l)
    (sp : s.getReg .x2 = 0x18d0) (sp' : v.getReg .x2 = 0x18d0)
    (link : s.getReg .x1 = resultPC l) (link' : v.getReg .x1 = resultPC l)
    (tree : s.getReg .x11 = v.getReg .x11) (key : seedWords s = seedWords v) :
    ∃ t w qs I, Builder h l s t qs ∧ Builder h l v w qs ∧
      (∀ q ∈ qs, permitted a q) ∧ Shared l I t ∧ Shared l I w
```

Expose the same four ordinary steps and build_prefix as in leaf_open.
Use the two traces beginning after the four instructions for
installedQueries. Those prologues save only the link and index and
leave the seed words, stack and x11 unchanged.

For source f k use g = f/12 and i = f%12. This also covers the final
short group. Take Built.cuts at g on each side. Fixed preserves both
seed words, so the two Batch objects operate with equal seed and
tree. Apply batch_agree on the group outputs and Stored.word to move
that equality to the final memory. Batch.bits and the same Stored.word
give the three one-bit flags. The address is exactly source f k by
triple_addr and 12*g+i = f. Choose I.triple from the first result and
I.tree from the first input. Using a fixed first builder also permits
a third run to be compared against that very same I.
