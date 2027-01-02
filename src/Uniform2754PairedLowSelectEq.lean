import Uniform2754PairedLowSelect
import Uniform2754PairedLowCarry
import Uniform2754PairedLowCut
namespace Alias29.PairLite.Tape.P1
section
theorem carryEq {q : ℕ} {B : Rates} {V : ℕ} (h : wideTest q B V = true) :
    carry q B V = B := by
  funext w f k x y z
  unfold carry
  split
  · rename_i p
    rcases p with ⟨rfl,hf,hk,rfl,rfl,rfl⟩
    have a := List.all_eq_true.mp h k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact (of_decide_eq_true (List.all_eq_true.mp a f (List.mem_range.mpr hf))).symm
  rfl
theorem packedEq {q D m V : ℕ} {B : Rates} {C : Columns}
    (e : B = sparseRoll registered 16 q D m)
    (h : ∀ x : Fin 9, test (joinedStep 16 (10-m) q D B) C x.val 1 = true)
    (w : wideTest q (joinedStep 16 (10-m) q D B) V = true) :
    packed q (joinedStep 16 (10-m) q D B) C V = sparseRoll registered 16 q D (m+1) := by
  rw [packed,memoEq,checkLookup h,carryEq w,joinedStepEq,e,sparseRollEq,sparseRollEq,roll]
#print axioms packedEq
end

abbrev Program := ℕ → PickRow
def play (K : Program) (q D : ℕ) : ℕ → Rates
  | 0 => finish q
  | n+1 => directOrWide (K (10-n)) (step registered 16 (10-n) q D (play K q D n))
def slot (K : Program) (j : ℕ) (C : Columns) : Program :=
  fun b => if b=j then retained C else K b
def beginPlan : Program := fun _ _ _ _ _ => true

theorem extPlan {K J : Program} {m : ℕ} (h : ∀ j, 11-m≤j → K j=J j)
    (q D : ℕ) : play K q D m = play J q D m := by
  induction m with
  | zero => rfl
  | succ n ih => rw [play,play,h _ (by omega),ih (fun j hj => h j (by omega))]

theorem layerEq {q D m V : ℕ} {B : Rates} {C : Columns} {K : Program}
    (hm : m≤10) (e : B = play K q D m)
    (h : ∀ x : Fin 9, test (joinedStep 16 (10-m) q D B) C x.val 1 = true)
    (w : wideTest q (joinedStep 16 (10-m) q D B) V = true) :
    layer q (joinedStep 16 (10-m) q D B) C V =
      play (slot K (10-m) C) q D (m+1) := by
  have y : play (slot K (10-m) C) q D m = play K q D m := by
    apply extPlan
    intro j hj
    rw [slot,if_neg (by omega)]
  rw [layer,memoEq,packed,memoEq,checkLookup h,carryEq w,joinedStepEq,e]
  conv_rhs => rw [play,y]
  simp only [slot,if_true]

theorem firstPlan (q D : ℕ) : memo (fastFinish q) = play beginPlan q D 0 := by
  rw [memoEq,fastFinishEq,play]
#print axioms layerEq
end Alias29.PairLite.Tape.P1
