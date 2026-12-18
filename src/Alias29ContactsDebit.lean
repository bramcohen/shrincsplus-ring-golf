import Alias29ContactsStrip
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 9500

variable {H : Type} [Fintype H] [DecidableEq H] (p : H → Path) (v : Word44)
  (b : Fin 11) (i : ℕ) (z : H → Fin (radix b.val))
  {m d x : ℚ}

def debit (m d x : ℚ) :=
  avg (fun y : Strip H => score p v m d x b.val i (Function.update y b z))

local notation "w" => fromRoute v
local notation "fr" => directionFrame p (fromRoute v) b.val z
local notation "next" => balance p v m d x (b.val+1)
variable (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x)
include hm hd hx

theorem debitPos : 0 ≤ debit p v b i z m d x :=
  div_nonneg (sum_nonneg fun _ _ => lanePos hm hd hx _ _) (by positivity)

theorem debitLinear : debit p v b i z m d x ≤ Lanes.frac fr * next 0 := by
  rw [debit,balance,avg,avg,←mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro y _
  rw [score,futureStep,score,ite_self]
  refine (Lanes.linear _ _ _ hm hd hx _ _).trans (le_of_eq ?_)
  rw [Lanes.pay,if_pos rfl,Lanes.mass,List.map_cons,List.prod_cons]
  unfold Lanes.mass
  ring

theorem debitFine (h : i ≠ 0) (l : liveAt p w (4*b.val)) (a : ¬darkSpot p w b.val) :
    debit p v b i z m d x ≤ ∑ j ∈ range 12,
      Lanes.splitMass fr j * next (Lanes.nextLane i j (fr).added) := by
  by_cases u : fullFrom p w (b.val+1)
  · simp only [debit,balance,avg,←mul_div_assoc,←sum_div,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sum_comm (s:=range 12)]
    apply sum_le_sum
    intro y _
    have e := (fullShift p w b.isLt).mpr ⟨l,a,u⟩
    simp only [score,if_pos e,if_pos u,futureStep]
    exact Lanes.oneStep m d x hm hd hx (fr) (future p v (b.val+1) y) i h
  have k (j : ℕ) : next j = next 0 := by simp [balance,avg,score,u]
  refine (debitLinear p v b i z hm hd hx).trans (le_of_eq ?_)
  calc
    _ = (∑ j ∈ range 12, Lanes.splitMass fr j) * next 0 := by
      have e : (fr).r=radix b.val := rfl
      simp only [Lanes.splitMass,Lanes.frac,e]
      rw [binTotal _ _ (fr).count]
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      rw [k (Lanes.nextLane i j (fr).added)]

def interior (p : H → Path) (v : Word44) (b : Fin 11) :=
  participants p (fromRoute v) b.val < 7 ∧ liveAt p (fromRoute v) (4*b.val) ∧
  liveAt p (fromRoute v) (4*(b.val+1)) ∧ darkSpot p (fromRoute v) b.val

def primary (m d x : ℚ) :=
  if interior p v b then 0 else debit p v b i z m d x
def vacantDebit (m d x : ℚ) :=
  if interior p v b then debit p v b i z m d x else 0

omit hm hd hx in
theorem divideExpense : primary p v b i z m d x + vacantDebit p v b i z m d x =
    debit p v b i z m d x := by simp [primary,vacantDebit];split <;> simp

#print axioms debitFine
#print axioms debitLinear
end
end Short2755.Primary.RootGame.Alias29.Reentry
