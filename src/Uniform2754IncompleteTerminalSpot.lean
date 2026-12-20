import Uniform2754IncompleteTerminalRepairProduct
import Uniform2754IncompleteTerminalSeed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
open _root_.Uniform2754.IncompleteEndFold (spot lin)
variable {R : Roots} {B a j m q r : ℕ}

def repairSum (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (j m r : ℕ) :=
  ∑ J ∈ (univ : Finset (Fin m)).powersetCard r, ∑ L ∈ plans B j m,
    ∑ v ∈ variants B bs j m L, ∏ i, unitFee p (GuardTile.flags J i) (v i)

theorem markProd (p : ℕ → ℚ≥0 × ℚ≥0) (l : ℕ) (J : Finset (Fin m)) :
    (∏ i, quoteAt p (GuardTile.flags J i) l) = scale (p l) m J.card := by
  rw [Partial.splitType (GuardTile.flags J) (fun b => quoteAt p b l),
    (GuardTile.splitFlags J).1,(GuardTile.splitFlags J).2,Fintype.card_fin,mul_comm]
  rfl

theorem repairSumLe (ok : Rates R) (ha : a ≤ 8) (hr : 0 < r → 2 ≤ q ∧ q ≤ 28)
    (lo : 36 ≤ B) (hj : B ≤ j) (stop : j < 44) (bs : List Bool) :
    repairSum (rates R a q 0) B bs j m r ≤
      (m.choose r : ℚ) * ((repairPrice m : ℚ) * scale (rates R a q 0 (spotLag B j m)) m r) := by
  let p := rates R a q 0
  have one (J : Finset (Fin m)) (hJ : J ∈ univ.powersetCard r) :
      (∑ L ∈ plans B j m, ∑ v ∈ variants B bs j m L,
        ∏ i, unitFee p (GuardTile.flags J i) (v i)) ≤
      (repairPrice m : ℚ) * scale (p (spotLag B j m)) m r := by
    have eq := (mem_powersetCard.mp hJ).2
    have h (i : Fin m) (hi : GuardTile.flags J i = true) : 2 ≤ q ∧ q ≤ 28 :=
      hr (eq ▸ card_pos.mpr ⟨i,of_decide_eq_true hi⟩)
    have v := sum_le_sum (s:=plans B j m) fun L hL =>
      productBound ok ha _ h bs hL
    rw [sum_const,nsmul_eq_mul,markProd,eq] at v
    refine v.trans (mul_le_mul_of_nonneg_right ?_ (by unfold scale;positivity))
    have le := (Nat.cast_le (α:=ℚ≥0)).mpr
      (show (plans B j m).card ≤ (repairMenu j m).card from card_filter_le _ _)
    exact_mod_cast le.trans (repairCount (lo.trans hj) stop m)
  have h := sum_le_sum one
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin] at h
  exact h

#print axioms repairSumLe
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
