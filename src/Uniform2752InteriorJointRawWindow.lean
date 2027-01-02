import Uniform2752InteriorJointEmitOps

/-! Reduce canonical raw payment to its finite physical matrix window. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Bands
open scoped Classical
set_option autoImplicit false

private theorem singleton_cross (p : Pair) (a : Allowance) :
    Dated.Cross {p} a ↔ Fits p a := by
  constructor
  · intro h
    exact h p (by simp) p (by simp)
  · intro h u hu v hv
    have eu : u = p := Finset.mem_singleton.mp hu
    have ev : v = p := Finset.mem_singleton.mp hv
    simpa [eu, ev] using h

/-- The in-window `Fits` comparisons are the remaining `RawPaid` premise. -/
theorem canonical_raw_window_iff (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) :
    Dated.RawPaid c ((jointLedgers k q c prev).data q c)
      (canonicalNeeds k c prev (bandRates k q c)) ↔
    ∀ b < 11,
      ∀ x ∈ ((jointLedgers k q c prev).data q c).flags b,
      ∀ p ∈ (0, x.plain) :: (Dated.flagSrc c b x).locals,
      ∀ n < Gather.size p.2, ∀ h ≤ p.2.l, ∀ m : Bool,
        Fits (upperPair k c prev (bandRates k q c) b x.f p.1 n h m)
          (Dated.rawFee ((jointLedgers k q c prev).data q c).den h m p.2 n) := by
  constructor
  · intro paid b hb x hx p hp n _ h _ m
    have hcross := paid b hb x hx p hp n h m
    change Dated.Cross
      {upperPair k c prev (bandRates k q c) b x.f p.1 n h m}
      (Dated.rawFee ((jointLedgers k q c prev).data q c).den h m p.2 n) at hcross
    exact (singleton_cross _ _).mp hcross
  · intro fits b hb x hx p hp n h m
    change Dated.Cross
      {upperPair k c prev (bandRates k q c) b x.f p.1 n h m}
      (Dated.rawFee ((jointLedgers k q c prev).data q c).den h m p.2 n)
    apply (singleton_cross _ _).mpr
    by_cases hg : n < Gather.size p.2 ∧ h ≤ p.2.l
    · exact fits b hb x hx p hp n hg.1 h hg.2 m
    · have hem := canonical_flag_matrix k q c prev b x hx p hp
      have ho : ¬ (n < Gather.size (opMatIn k c prev (bandRates k q c) b x.f p.1) ∧
          h ≤ (opMatIn k c prev (bandRates k q c) b x.f p.1).l) := by
        rw [← hem]
        exact hg
      rw [upperPair_outside k c prev (bandRates k q c) b x.f p.1 n h m ho]
      have hfee : Dated.rawFee ((jointLedgers k q c prev).data q c).den h m p.2 n =
          ⟨0, 0, 0⟩ := by
        simp [Dated.rawFee, hg]
      rw [hfee]
      constructor <;> simp

#print axioms canonical_raw_window_iff
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
