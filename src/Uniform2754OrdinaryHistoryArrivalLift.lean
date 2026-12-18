import Uniform2754OrdinaryHistoryArrivalState
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {g : H → Status}
    {F G : Paired.Local H} {B z : ℚ}

def safeNext (b : ℕ) (F : Paired.Local H) : Quotes H :=
  fun _ i s v => if domain (b+1) v then F i s v else 0

theorem restrictFee (h : domain b g) (f : Fin 4 → Bool) (i s : Bool) :
    advanceFee u b f defer (fun _ => F) i s g =
    advanceFee u b f defer (safeNext b F) i s g := by
  unfold advanceFee
  apply sum_congr rfl
  intro d _
  apply congrArg (fun x => x/(radix b:ℚ)^Fintype.card H)
  unfold jointSum
  refine sum_congr rfl fun a _ => sum_congr rfl fun e _ => sum_congr rfl fun t _ => ?_
  simp only [quoteWord,safeNext,if_pos (next h e)]

theorem keepMono (k : ℕ) (h : domain b g) (f : Fin 4 → Bool) (i s : Bool)
    (le : ∀ l o v,domain (b+1) v → F l o v ≤ G l o v) :
    keepFee u b k f defer (safeNext b F) i s g ≤
    keepFee u b k f defer (fun _ => G) i s g := by
  unfold keepFee
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold jointSum
  refine sum_le_sum fun a _ => sum_le_sum fun e _ => sum_le_sum fun t _ => ?_
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => costPos ..)
  unfold kept
  split
  · simp only [quoteWord,safeNext,if_pos (next h e)]
    exact mul_le_mul_of_nonneg_left (le _ _ _ (next h e)) (nonnegAvg _)
  exact le_rfl

theorem keepZero (f : Fin 4 → Bool) (i s : Bool) (Q : Quotes H) :
    keepFee u b 0 f defer Q i s g = 0 := by
  unfold keepFee
  apply sum_eq_zero
  intro d _
  apply div_eq_zero_iff.mpr
  left
  unfold jointSum
  refine sum_eq_zero fun a _ => sum_eq_zero fun e _ => sum_eq_zero fun t _ => ?_
  simp only [kept,zero_add,if_neg (not_lt.mpr (obligated e)),mul_zero]

theorem localCap (hu : Width u) (hq : Fintype.card H ≤ 28) (h : domain b g)
    (f : Bits 4) (i s : Bool) (hB : 0 ≤ B)
    (cap : ∀ l o v,domain (b+1) v → F l o v ≤ B) :
    linear u b f defer F i s g ≤ 9*B := by
  have r (l o v) : safeNext b F (b+1) l o v ≤ B := by
    unfold safeNext
    split
    · exact cap _ _ _ (by assumption)
    exact hB
  rw [linear,restrictFee h]
  apply (advanceCut (k:=0) hu (fun j => empty u b (h j)) hq hB _ _ _ _ _ r
    (z:=1) (by norm_num)).trans
  rw [keepZero]
  cases i <;> norm_num <;> linarith

def multiplier (z : ℚ) (k : ℕ) := (1+z/32)^28/z^k*((1+49/256:ℚ)^3*2)

theorem localStep (k : ℕ) (hz : 1 ≤ z)
    (hu : Width u) (hq : Fintype.card H ≤ 28) (h : domain b g)
    (f : Bits 4) (i s : Bool) (hB : 0 ≤ B)
    (cap : ∀ l o v,domain (b+1) v → F l o v ≤ B)
    (le : ∀ l o v,domain (b+1) v → F l o v ≤ G l o v) :
    linear u b f defer F i s g ≤
      keepFee u b k (stencil b f) defer (fun _ => G) i s g + B*multiplier z k := by
  have r (l o v) : safeNext b F (b+1) l o v ≤ B := by
    unfold safeNext
    split
    · exact cap _ _ _ (by assumption)
    exact hB
  rw [linear,restrictFee h]
  apply (advanceCut (k:=k) hu (fun j => empty u b (h j)) hq hB _ _ _ _ _ r hz).trans
  apply add_le_add (keepMono _ h _ _ _ le)
  have nz : 0 < z := by linarith
  unfold multiplier
  rw [←mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases i <;> norm_num

#print axioms localStep
#print axioms localCap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
