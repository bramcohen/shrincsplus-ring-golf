# Physical dates only at vertices of supported fixed-menu traces

In InteriorFold.Joint.History, use a predicate L on eleven-step traces.
Ultimately L u is support of the fixed-menu source at the endpoint
chosen by u. No decidability or explicit list of supported states is
required.

```lean
abbrev Trace11 := Program.Trace State 11
abbrev Weight := ℕ → State → State → ℚ

def reached (L : Trace11 → Prop) (b : ℕ) (s : State) :=
  ∃ u, L u ∧ ∃ i : Fin 11, i.val = b ∧ vert u.1 u.2 i.castSucc = s

def restrictRows (L : Trace11 → Prop) (w : Weight) : Weight :=
  fun b s x => if reached L b s then w b s x else 0

theorem dateTransfer {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ} {p : Inputs}
    {g g' : Program State} {b : ℕ} {s : State}
    (weight : g'.w b s = g.w b s) (marking : g'.mark b s = g.mark b s)
    (date : PhysicalDate phys H p g addr b s) : PhysicalDate phys H p g' addr b s

theorem restrictDates {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ} {p : Inputs}
    {u q : ℕ} {G : ℕ → ℕ → ℚ} {w : Weight} {L : Trace11 → Prop} {j : Fin 11}
    (paid : ∀ t, L t → ∀ i : Fin 11, PhysicalDate phys H p
      (scaled (program u q G w) j handoff) addr i.val (vert t.1 t.2 i.castSucc)) :
    (∀ s, PhysicalDate phys H p (scaled (program u q G (restrictRows L w)) j handoff)
      addr j.val s) ∧
    ∀ b, b < 11 → b ≠ j.val → ∀ s, PhysicalDate phys H p
      (program u q G (restrictRows L w)) addr b s
```

PhysicalDate uses the program only in its row and mark at that state.
Inspect each constructor. For inactive rows transport the zero equality.
For ordinary rows keep the selected change source and step, transporting
the mark in the step and the weight in the bound. At the first date do
the same with the family of steps and the mixture bound.

An unreached row after restriction is inactive even after scaling.
On a reached row choose its witness trace and index. The restricted
scaled row agrees with the original scaled one at this vertex, and
marks agree definitionally. Apply dateTransfer. At a non-first date
remove the scaling by the same lemma because the divisor is one.
Nonnegativity need only be shown on reached rows. Every Quoted proof
on a live trace also transfers, since its rowWeight reads a reached
row, while code, laws and split prices are independent of w.

If L is the fixed-menu support, traceSupported and quoteTrace allow
the varying selector to use exactly these witnesses. In particular
we never require a flag in a block at an unreachable state and never
assign artificial probability to one.
