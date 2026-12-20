import Uniform2754IncompleteTerminalSpot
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
open _root_.Uniform2754.IncompleteEndFold (spot lin pmul pone Poly)
variable {R : Roots} {B a w i q r : ℕ}

def slotSum (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (j m r : ℕ) :=
  if 1 ≤ m ∧ m ≤ 28 then repairSum p B bs j m r else 0

theorem slotNN (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (j m r : ℕ) :
    0 ≤ slotSum p B bs j m r := by
  unfold slotSum repairSum
  split
  · refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      prod_nonneg fun _ _ => ?_
    unfold unitFee
    split <;> positivity
  exact le_rfl

theorem slotLe (ok : Rates R) (ha : a ≤ 8) (hr : 0 < r → 2 ≤ q ∧ q ≤ 28)
    (lo : 36 ≤ B) (hw : B ≤ w) (stop : w+4 ≤ 44) (hi : i < 4) (bs : List Bool) (m : ℕ) :
    slotSum (rates R a q 0) B bs (w+i) m r ≤
      (spot repairPrice (rates R a q 0) 28 (w-B+i+1) m r : ℚ) := by
  rw [slotSum,spot]
  split
  · rw [lin,if_pos rfl]
    have e : w-B+i+1+(if 1 < m then 1 else 0) = spotLag B (w+i) m := by
      unfold spotLag
      omega
    rw [e]
    refine (repairSumLe (m:=m) ok ha hr lo (by omega : B ≤ w+i) (by omega) bs).trans ?_
    unfold scale
    push_cast
    exact le_of_eq (by ring)
  simp

def repairRows (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (w : ℕ) :
    List ℕ → ℕ → ℕ → ℚ
  | [], h, r => (pone h r : ℚ)
  | i::is, h, r => ∑ m ∈ range (h+1), ∑ d ∈ range (r+1),
      slotSum p B bs (w+i) m d * repairRows p B bs w is (h-m) (r-d)

theorem rowsLe (ok : Rates R) (ha : a ≤ 8) (hr : 0 < r → 2 ≤ q ∧ q ≤ 28)
    (lo : 36 ≤ B) (hw : B ≤ w) (stop : w+4 ≤ 44) (bs : List Bool)
    (L : List ℕ) (small : ∀ i ∈ L, i < 4) (h : ℕ) :
    repairRows (rates R a q 0) B bs w L h r ≤
      (L.foldr (fun i acc => pmul (spot repairPrice (rates R a q 0) 28 (w-B+i+1)) acc)
        pone h r : ℚ) := by
  induction L generalizing h r with
  | nil => exact le_rfl
  | cons i L ih =>
    rw [repairRows,List.foldr_cons,pmul]
    simp only [NNRat.cast_sum,NNRat.cast_mul]
    refine sum_le_sum fun m _ => sum_le_sum fun d hd => ?_
    have le := mem_range.mp hd
    apply le_trans (mul_le_mul_of_nonneg_left (ih (r:=r-d) (fun _ => hr (by omega))
      (fun j hj => small j (by simp [hj])) (h-m)) (slotNN ..))
    exact mul_le_mul_of_nonneg_right (slotLe ok ha (fun _ => hr (by omega)) lo hw stop
      (small i (by simp)) bs m) (by positivity)

#print axioms rowsLe
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
