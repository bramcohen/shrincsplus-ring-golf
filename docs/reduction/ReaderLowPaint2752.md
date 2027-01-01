# Identify every target in the current signer row

W21.172 at d23655e6c follows NonceLowMarks2752. With the parameters
of signerRows and using the opens of AllRows.turn, the local target is

~~~lean
theorem signerPaint {r g o : MachineState} {j i : ℕ}
    (lo : 2 ≤ j) (hi : j ≤ 45) (par : Params ret.a r)
    (fr : Frame m r) (before : g.mem = r.mem) (tags : Tags j r g)
    (bound : i < width (Forward.depth ret.a) j)
    (cur : Computed x.h g o j i (degree r j))
    (above : j < 45 → AllAt ret.a
      (rowNodes (widen (packed x.p)) (U (sampled x.sk x.h) x.h)) (j+1) r) :
    ∀ c, c ≤ 46 → ∀ e, e ≤ degree r j →
      target g j c (w (initial i j+256*e)) →
      atWord o (cell c) = stageNode (widen (packed x.p)) (U (sampled x.sk x.h) x.h)
        ⟨j,lo,hi⟩ ⟨i,bound.trans_le (width_max _ _)⟩ e
~~~

Use Computed.paint with stageNode. At j = 45 extend the SeedPort
frame back to m by fr and before. Apply portKey, portRead and seedLabel.
Use seedFollows with tags.seed. At a smaller row, tags.guard is zero.
Transport both child labels by before, childFits and above, then use
rowNodeAt twice and parentStepAt. For the recurrence apply parentFollows.
In both cases the header follows from before and par.head.
