# From PRF calls to the installed leaf builder

In LowerLeaf set seedWords s to s.getMem 24 ++ s.getMem 16 and define
the following ordered list and conclusions.

```lean
def groupList (l : Layer) (seed : BitVec 128) (tree : Word) (g j : ℕ) : ℕ → List Query
  | 0 => []
  | n+1 => wirePrfHt (layer l) tree.toNat g j seed :: groupList l seed tree g (j+1) n

theorem collectList (r : Word) (h : Hash) (c : Before l s seed tree g j n)
    (hj : j+n ≤ 13) (inv : Invariant l s) :
    ∃ t, Logged l h r s t (groupList l seed tree g j n)

theorem groupQueries (a : Addr) (r z : Word) (hg : g < groups l)
    (rs : Ready l s g tree) (rv : Ready l v g tree)
    (p : Group l h s t g tree) (q : Group l h v w g tree)
    (seedEq : seedWords s = seedWords v) (left : Invariant l s) (right : Invariant l v) :
    Twin l h a r z s t v w (groupBlocks l g)

theorem builderQueries (a : Addr) (h : Hash) (pc : s.pc = base l) (pc' : v.pc = base l)
    (sp : s.getReg .x2 = 0x18d0) (sp' : v.getReg .x2 = 0x18d0)
    (treeEq : s.getReg .x11 = v.getReg .x11) (seedEq : seedWords s = seedWords v) :
    ∃ t w, Twin l h a (s.getReg .x1) (v.getReg .x1)
      (s.setReg .x1 0) t (v.setReg .x1 0) w (All.blocks l)
```

At each PRF iteration expose the store and ECALL from LowerLeafCall.issue.
The header, seed, index and pads determine wirePrfHt. Its first byte is
one by packHdr0, so any address is allowed. The singleton accounts for
the entire block count of turn_exact. Apply Logged.complete to get to
the next Before and iterate. Prepend setup_run and use complete again
on the first Exact in Group.trace. This covers initialization and
conversion even though neither occurs in the list. The two seed words
and tree index agree, giving identical lists and matching Batch inputs.
Append batchQueries. The lengths sum to groupBlocks by definition.

Induct over the unsigned number of remaining groups. Construct the two
actual Group witnesses with group_run_all. Their frames preserve 16
and 24, and their stack and next fields supply the next inputs whenever
there is a group left. For zero groups return empty traces without
requiring a Ready at the exit. Prepend start on each zero-link machine,
whose only memory change can be at 0x2008. The original links are
reinstalled by Logged. Finally use traceLength to identify these lists
with the ones in any two installed build_prefix results with the same
entry data and full block counts. This permits the existing time and
storage witnesses to be reused verbatim.
