import Alias29ContactsPairExit
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

namespace Paired

def Available (radius i : ℕ) (mark : Bool) :=
  (radius=1 ∨ radius=2 ∨ radius=4) ∧ (radius=4 → i=0 → mark=true)
def prepaid (radius : ℕ) (mark : Bool) := if mark then 1 else radius
def premium (radius : ℕ) (mark : Bool) := if mark then radius else 1

/-- In units of 1/4096. Age counts whole words since the word of departure. -/
def enter (age slot tag : ℕ) : ℕ :=
  if age ≤ 1 then 0
  else if age = 2 then (if slot < 2 ∧ tag ≠ 4 then 0 else 2*tag)
  else if age = 3 then (if slot < 2 then 2*tag else 2)
  else 1

/-- In units of 1/2048. -/
def guard (age tag : ℕ) : ℕ :=
  if age ≤ 1 then 0
  else if age = 2 then (if tag = 4 then 16 else 0)
  else if age = 3 then (if tag=1 then 4 else 8)
  else 1

theorem byAge {n charge : ℕ} (l : 8≤n)
    (a : n<9 → 8≤charge) (b : n<10 → 4≤charge)
    (c : n<11 → 2≤charge) (d : 1≤charge) :
    ceiling (2^n) * 2048 ≤ charge * 2^n := by
  by_cases k : 11 ≤ n
  · exact (ceilingPower k (by decide)).trans ((one_mul (2^n)).symm.le.trans (Nat.mul_le_mul_right _ d))
  by_cases j : 10 ≤ n
  · apply le_trans _ (Nat.mul_le_mul_right _ (c (by omega)))
    have := ceilingPower j (by decide)
    norm_num at this
    omega
  by_cases m : 9 ≤ n
  · apply le_trans _ (Nat.mul_le_mul_right _ (b (by omega)))
    have := ceilingPower m (by decide)
    norm_num at this
    omega
  apply le_trans _ (Nat.mul_le_mul_right _ (a (by omega)))
  have := ceilingPower l (by decide)
  norm_num at this
  omega

variable {a w : Path} {s n i j age r : ℕ} {mark : Bool}

theorem demandPrice (h : Released a w s r) (back : Demand a w (s+n))
    (ok : Available r i mark) (hi : i < 4) (hj : j < 4) (eq : 1+i+n=4*age+j) :
    ceiling (2^n) * 4096 ≤ prepaid r mark * enter age j (premium r mark) * (2*2^n) := by
  obtain ⟨u,g⟩ := ok
  have l := ageDemand h back
  have v := ageNarrow (n:=n) h
  have b : 8 ≤ n := by omega
  suffices k : ceiling (2^n) * 2048 ≤ prepaid r mark * enter age j (premium r mark) * 2^n by
    rw [←Nat.mul_assoc,Nat.mul_right_comm _ 2]
    omega
  have e : 2 ≤ age := by omega
  rw [enter,if_neg (by omega)]
  have early : age = 2 → j < 2 → premium r mark = 4 := by
    intro y z
    have rr : r = 4 := by
      by_contra f
      have d := v (by omega) back
      omega
    have m := g rr (by omega)
    simp [premium,rr,m]
  by_cases y : age=2
  · rw [if_pos y,if_neg (show ¬(j<2 ∧ premium r mark ≠ 4) from fun q => q.2 (early y q.1))]
    rcases u with rfl|rfl|rfl
    all_goals try have d := v (by decide) back
    all_goals cases mark <;> simp only [prepaid,premium,Bool.false_eq_true,if_false,if_true] <;> apply byAge b <;> omega
  rw [if_neg y]
  rcases u with rfl|rfl|rfl
  all_goals try have d := v (by decide) back
  all_goals cases mark <;> simp only [prepaid,premium,Bool.false_eq_true,if_false,if_true] at *
  all_goals split_ifs <;> apply byAge b <;> omega

theorem guardPrice (h : Released a w s r)
    (back : Support ((a.site (s+n)).val-(w.site (s+n)).val : ℤ))
    (ok : Available r i mark) (hi : i < 4) (eq : 1+i+n=4*age) :
    ceiling (2^n) * 2048 ≤ prepaid r mark * guard age (premium r mark) * 2^n := by
  obtain ⟨u,g⟩ := ok
  obtain ⟨l,k,m⟩ := ageOuterGuard h back
  have e : 2 ≤ age := by omega
  rw [guard,if_neg (by omega)]
  by_cases b : 8 ≤ n
  · rcases u with rfl|rfl|rfl
    all_goals cases mark <;> simp only [prepaid,premium,Bool.false_eq_true,if_false,if_true] at *
    all_goals split_ifs <;> apply byAge b <;> omega
  have t : r=4 := by omega
  have x := g t (by omega)
  rw [t,x,if_pos (show age=2 by omega)]
  have u := ceilingPower (show 7 ≤ n by omega) (by decide)
  norm_num [prepaid,premium] at u ⊢
  omega

#print axioms guardPrice
#print axioms demandPrice
end Paired
end Short2755.Primary.RootGame.Alias29.Reentry
-- probe orig032 1231
