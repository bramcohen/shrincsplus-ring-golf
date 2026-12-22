import Uniform2754IncompleteD1Anchored
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Layout _root_.Uniform2754.D1.Fresh
open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
open _root_.Uniform2754.SideEval.Wide (digit)
set_option exponentiation.threshold 4096

structure MomentFields (i : Fin 28) (j : Fin 44) (k : Fin 3) (A : ℚ≥0) (a : ℕ) where
  prices : ℕ × ℕ → ℕ → ℚ
  cost : ℕ × ℕ → ℕ
  w : ℕ
  scale : ℚ
  pos : 0 < scale
  room : (1 + ∑ z ∈ classes (i.val+1), cost z) * 9^(i.val+1) < 2^w
  checked : ∀ z ∈ classes (i.val+1), ∀ b ∈ 28::plan j k, z.1 ≤ b →
    anchorCost rankPrice ⟨Event.width k,b,j.val⟩ z ≤ prices z b
  round : ∀ z ∈ classes (i.val+1),
    selectedPrice (Event.width k) z.1 (i.val+1) (plan j k) (prices z) * scale ≤ cost z
  fields : ∀ d ≤ i.val+1,
    (d.factorial : ℚ) * digit w d
      (profileSum (classes (i.val+1)) cost (classRates (i.val+1)) w) * rateScale k j ^ d *
        (A : ℚ) ≤ (digit 352 (i.val+1-d) a : ℚ) * scale

theorem MomentFields.boundAt {i : Fin 28} {j : Fin 44} {k : Fin 3} {A : ℚ≥0} {a : ℕ}
    (x : MomentFields i j k A a) (short : j.val ≤ 27) (d : ℕ) (hd : d ≤ i.val+1) :
    moments j k i d * A ≤ (digit 352 (i.val+1-d) a : ℚ≥0) := by
  have h := anchoredMoments k j short i x.prices x.cost x.w x.scale
    x.pos.le x.room x.checked x.round d
  apply NNRat.coe_le_coe.mp
  push_cast
  apply le_of_mul_le_mul_right _ x.pos
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h (NNRat.coe_nonneg _)).trans (x.fields d hd)

theorem MomentFields.bound {i : Fin 28} {j : Fin 44} {k : Fin 3} {A : ℚ≥0} {a : ℕ}
    (x : MomentFields i j k A a) (short : j.val ≤ 27) (t : ℕ) (ht : t < i.val) :
    moments j k i (t+2) * A ≤ (digit 352 (i.val-1-t) a : ℚ≥0) := by
  rw [show i.val-1-t = i.val+1-(t+2) by omega]
  exact x.boundAt short _ (by omega)

#print axioms MomentFields.bound
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
