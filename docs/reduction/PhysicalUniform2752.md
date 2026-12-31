# One concrete grid for a reader with constant rows

Use the rebound signer at 09fb8e3a4 with the imports of FixedReader,
Uniform2752ReaderLogAssembly and ReaderMeasureMask2752. In the namespace
and opens of physicalReader, open LogRows and use this statement.

```lean
theorem physicalUniform {I : Type} (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (Q : ℕ) (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (D : Finset ShrincsGolf.Query) (domain : logDomain a ⊆ D)
    (C : LogRows.Calls D) :
    let hb := (log_book_sub a).trans domain
    ∀ (ft : ∀ t x, UpperFacts (Ut₀ hb C) t x 3)
      (fs : ∀ s x, UpperFacts (Us₀ hb C) s x 2)
      (fb : ∀ b x, UpperFacts (Ub₀ hb C) b x 1)
      (fo : ∀ p x, OwnerFacts (Uo₀ hb C) p x)
      (rows : RowsPremise D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
        (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C))
      {Z : Type} [Fintype Z] (T : Tags (RawTable × Experiment.Seed D) Z)
      (rep : T.Represents (avgKeys nu (Experiment.original D)))
      (hu : ∀ k, T.live k → usable (LogRows.failure hb C k))
      (full : ∀ k, usable (LogRows.failure hb C k) → 0 < T.mass k → T.live k)
      (panels : T.B → PhysicalTag SignerLog.sub.sizes I)
      {Ω : Type} [Fintype Ω] [Nonempty Ω] {Usable : Ω → Prop} {X fee : PairValues Ω}
      {η : Ω → Fin (2^128) → Fin (2^128) → Prop} (b : T.B),
      GridBounds (LogRows.failure hb C) T Q (slots T a Q panels b) hu Usable X fee η →
      logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X) →
      ∃ r : LogReader a Q, UniformRows r
```

The domain includes the book through log_book_sub. Use its inclusion
proof and exactly C in the four constant functions and in failure.
Ignore the extra table and key arguments of each local fact.
LogRows.failure unfolds to the productFail for precisely these four
functions. Apply [changeDefault](ShellInstalled2752.md) to supply the
bound at every tag from the one at b. In particular, changing the
quiet player at none can change the underlying function slots, while
each summand of source uses the same some slot. Keep X unchanged
in transfer. Apply physicalReader with those arguments. It unfolds to
preparedReader whose four projections are those constant functions,
so each pointwise equality of UniformRows follows by reflexivity.
This is the existential used by [FixedReader](FixedReader2752.md).
It leaves the fact producers, row premise, live representation,
physical panels, one grid proof and its transfer as inputs.
