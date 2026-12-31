# One verifier witness for both release obligations

Use the namespace and opens of ReaderVerifierRelease2752 at
`bramcohen/astra-w22-nonce` `0254befc1`. The list and answer in
[ReaderPopulation2752](../../src/ReaderPopulation2752.lean) are
functions of the usable exterior and key halves. Their definitions
must precede the proofs of StepsOff and signal, but the successful
execution yielding them can require the premises of both proofs.

## Local statement

```lean
theorem release_choose {K : Type} (pg : Programs size) (sk : SecretKey)
    (h : Hash) (p : Service size (K × Coord)) (t : Raw size Bool)
    (x : K × Coord → Label) (N : Nat) (Kp Gen Fail E : Prop)
    (bad : Nat → Prop) (P : Point)
    (supply : Kp → ¬ Gen → (¬ ∃ j < N, bad j) →
      (∀ i ≤ N, real pg sk h p t i = Run p t x i) → ¬ Fail → ¬ E →
      let es := (Run p t x N).1.2
      ∃ (xs : List Answer) (y : Answer) m pk (d : Decoded h m) need log g r T,
        Machine pg sk h m pk d es need log ∧
        Nonempty (Installed pg sk h m d es need P xs y E g r T)) :
    ∃ b : List Answer × Answer,
      StepsOff pg sk h p t x (fun _ => 1) Kp bad Gen False Fail False E
        P b.1 b.2 N ∧
      (Kp → ¬ Gen → (¬ ∃ j < N, bad j) →
        (∀ i ≤ N, real pg sk h p t i = Run p t x i) →
        event P b.1 b.2 → E)
```

## Proof

Let C be the conjunction of the six antecedents of supply in order.
Split classically on C.

* Given C, apply supply and eliminate the existential in the
  propositional goal. Choose (xs,y) from this witness. In release_pair
  the premise Fail → xs = [] follows by contradiction with the fifth
  conjunct. For its supply argument ignore the six new proofs and
  return the remaining witnesses from this same decomposition. All
  data indices, including es, are fixed before C. The conclusion does
  not depend on which proofs of C were used.
* Given ¬ C choose ([],0). The off equation is reflexive. For the
  supply argument of release_pair the six proofs together contradict
  ¬ C. Eliminate that contradiction into the requested existential.

This establishes the conjunction before any choice over indices.
In particular a different selection of Installed for the signal
proof is unnecessary. The supply argument must work before assuming
event P xs y. Adding that event as an extra premise would make the
construction circular.

## Grid specialization

Take P = Final2754P.Interval.point2752 from
[Uniform2752FinalPPoint2752](../../src/Uniform2752FinalPPoint2752.lean).
In the notation of the target take Kp = Keep, Gen = IGen, Fail = I ∨ L,
E = η, bad = gridIE (gridIEP for the parameterized grid), N = Q − 6.
Use the full destination hash, service, tree and labels of the same
usable exterior and key halves. Assume the local supply for every
such triple. Apply release_choose at each triple to get a proof h ω a s
of existence. Define b ω a s = Classical.choose (h ω a s). Set xsA to
the first projection of b and yA to its second. The two projections
of Classical.choose_spec (h ω a s) give so and signal definitionally.

The separate global y in installedPath2752_gates_pop can be zero
in Fin (2^256). In [ReaderResidual2752](../../src/ReaderResidual2752.lean)
the call to descentK_reader uses that y with the empty list. No
equation y = yA ω a s is required. This argument leaves the actual
joint supplier of Machine and Installed in §5.8, including coverage,
alarm, writer and the comparison of full and restricted hashes.
