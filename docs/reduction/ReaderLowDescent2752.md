# Preserve every sibling write and the guard

W21.173, NonceLowMarks2752 on 813587930. Write degreeNode p u j i e
for stageNode p u at the indicated row and column when they are valid,
with zero outside that range. Use the invariant

~~~lean
structure Written (A : Accepted) (p : Position) (u : Loc → Lab)
    (j : ℕ) (s : MachineState) : Prop where
  guard : j < 45 → atWord s (cell 0) =
    degreeNode p u 45 (active A 45) (Forward.value A 46+13)
  sibling : ∀ m, j < m → m ≤ 45 → atWord s (cell (m+1)) =
    degreeNode p u m (other A m) (Forward.value A m)
~~~

For the actual signer and stored log use p = widen (packed x.p)
and u = U (sampled x.sk x.h) x.h. At the current row j take
signerPaint for the sibling using the mate target of endLayer and
its digit bound. At row 45 take it again for cell zero using the
guard target and degree at most 35. Transport via atWord_move.
LayerAt.upper keeps all higher siblings and LayerAt.first keeps
the guard below row 45. Thus Written j implies Written (j-1)
at the end of this turn. Follow AllRows.descend with this additional
invariant. At the initial row Written 45 holds vacuously. At the
end Written 1 covers precisely rows 2 through 45 and the guard.
