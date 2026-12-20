import Uniform2754IncompleteTerminalLedgerFit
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
namespace Ledger
variable {B : ℕ} {S U T F : Finset (Fin n)} {w e : Shape n} {bs : List Bool}
    {c : Ledger n} {p : ℕ → ℚ≥0 × ℚ≥0}

def reframed (B : ℕ) (bs : List Bool) (w : Shape n) : Shape n :=
  (bs,fun i => reframe B bs (w.2 i))

theorem guardCharge (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (U : Finset (Fin n))
    (w : Shape n) (dis : Disjoint T F) :
    (∏ i ∈ T ∪ F, atGuard p B bs (F ∩ U) T w i) =
      ((1:ℚ)/4)^T.card * rowFee p F U (reframed B bs w) := by
  rw [prod_union dis,←prod_const]
  congr 1
  · exact prod_congr rfl (fun i hi => by rw [atGuard,if_pos hi])
  apply prod_congr rfl
  intro i hi
  have no : i ∉ T := fun h => disjoint_left.mp dis h hi
  simp [atGuard,no,hi,reframed]

theorem Fits.freshFee (a : c.Fits p B bs S U T w e) :
    rowFee p (c.freshSet B S) U e = rowFee p (c.freshSet B S) U (reframed B bs w) := by
  apply prod_congr rfl
  intro i hi
  rw [a.fresh i hi]
  rfl

theorem repairNN (c : Ledger n) (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (U : Finset (Fin n)) :
    0 ≤ c.repairFees p B U := by
  unfold repairFees
  apply mul_nonneg _ (rowFeeNN ..)
  split
  · exact rowFeeNN ..
  exact zero_le_one

theorem fitsCharge (hi : B ≤ 44) (sub : U ⊆ S) (dis : Disjoint T (c.freshSet B S))
    (A : Finset (Shape n)) (h : ∀ e ∈ A, c.Fits p B bs S U T w e) :
    ∑ e ∈ A, turnCharge p U S e ≤
      (1 / 2^(44-B) : ℚ) * (c.staticFee p B U *
        ((∏ i ∈ T ∪ c.freshSet B S, atGuard p B bs (c.freshSet B S ∩ U) T w i) / 4)) := by
  rw [guardCharge p B bs U w dis]
  let k := c.repairFees p B U * (rowFee p (c.freshSet B S) U (reframed B bs w) / 4)
  have nn : 0 ≤ k := mul_nonneg (repairNN ..) (div_nonneg (rowFeeNN ..) (by norm_num))
  have eq (e) (he : e ∈ A) : turnCharge p U S e =
      (1 / 2^(44-B) : ℚ) * (rowFee p (c.ordinaryLabels B) U e * k) := by
    rw [c.chargeSplit B S U p e sub (h e he).len hi (h e he).sets (h e he).repair,
      (h e he).freshFee]
  rw [sum_congr rfl eq,←mul_sum,←sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right (fitsSum A h) nn) ?_
  unfold k staticFee
  exact le_of_eq (by ring)

#print axioms fitsCharge
end Ledger
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
