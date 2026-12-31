import Uniform2752TerminalThree
import Uniform2754ChainRadiusProofJointShiftLightSixTransfer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Paired Paired.Duty.RefinedGate
namespace Reuse.Later.Six
set_option autoImplicit false
set_option maxHeartbeats 950000

abbrev PairCheck (u b q : ℕ) (F G : CountFee) :=
  ∀ k : Fin (q+1), ∀ h : Bool,
    max (countRun u b q F h (peakWindow q k.val (min 1 (q-k.val))))
        (countRun u b q F h (peakWindow q k.val (min 2 (q-k.val)))) ≤ G h k.val

theorem pairCheck_iff (u b q : ℕ) (F G : CountFee) (hu : 2 ≤ u) :
    PairCheck u b q F G ↔ TaggedCount u b q F G := by
  rw [tagged_two u b q F G (three_hs u b hu)]
  constructor
  · exact fun ck k hk h => ck ⟨k, Nat.lt_succ_of_le hk⟩ h
  · exact fun ck k h => ck k.val (Nat.le_of_lt_succ k.isLt) h

theorem pair_invoice {q : ℕ} {Z : WideFinal.SmallLane.Panel} {V : CountFee}
    (ok : WideFinal.SmallLane.Prices q Z) (lo : 3 ≤ q) (hi : q ≤ 6)
    (cert : TaggedOK.ReadyEnd q Z V) (i : Fin 3) (W : Counter) (eq : W 0 = V)
    (steps : ∀ m < 6, PairCheck (Event.width i) (6-m) q (W m) (W (m+1))) :
    TaggedOK q i W (firstPrice V) := by
  have hu : 2 ≤ Event.width i := by fin_cases i <;> decide
  exact TaggedOK.readyInvoice ok lo hi cert i W eq fun m hm =>
    (pairCheck_iff _ _ _ _ _ hu).mp (steps m hm)

theorem pair_direct {t : Fin 28} {H : Thresholds} {i : Fin 3} {W : Counter}
    {v : Fin 8 → ℕ} {Z : WideFinal.SmallLane.Panel}
    (ok : WideFinal.SmallLane.Prices (t.val+1) Z) (lo : 3 ≤ t.val+1) (hi : t.val+1 ≤ 6)
    (cert : TaggedOK.ReadyEnd (t.val+1) Z (W 0))
    (steps : ∀ m < 6, PairCheck (Event.width i) (6-m) (t.val+1) (W m) (W (m+1)))
    (prices : ∀ p : Fin 8,
      scaled t (H i t).1 (H i t).2 i W (firstPrice (W 0)) p.val ≤ (v p : ℚ) / 10^9) :
    TaggedOK.WidthBound t H i W (firstPrice (W 0)) v :=
  ⟨pair_invoice ok lo hi cert i W rfl steps, prices⟩

#print axioms pairCheck_iff
#print axioms pair_invoice
#print axioms pair_direct

end Reuse.Later.Six
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
