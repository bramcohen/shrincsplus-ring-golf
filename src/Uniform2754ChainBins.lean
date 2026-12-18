import Alias29ContactsDebit
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Contacts Finset Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {H : Type} [Fintype H] [DecidableEq H] {m d x : ℚ}
variable {p : H → Path} {v : Word44} {b : Fin 11} {r : H → Run}

theorem payAnti (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (l : List Lanes.Frame) {i j : ℕ} (le : i ≤ j) :
    Lanes.pay m d x l j ≤ Lanes.pay m d x l i := by
  by_cases h : i = 0
  · subst i
    simpa only [Lanes.pay,ite_true] using Lanes.linear m d x hm hd hx l j
  have k : j ≠ 0 := by omega
  rw [Lanes.pay,if_neg k,Lanes.pay,if_neg h]
  have fac : Lanes.factor j ≤ Lanes.factor i := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) le)
  exact quoteMono hm (by unfold Lanes.factor; positivity)
    (mul_nonneg hx (Lanes.massPos l)) le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fac hd) (by positivity))

theorem balanceAnti (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (p : H → Path) (v : Word44) (b : ℕ) {i j : ℕ} (le : i ≤ j) :
    balance p v m d x b j ≤ balance p v m d x b i := by
  unfold balance avg score
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun y _ => payAnti hm hd hx _ (by split <;> omega)

def arrivals (r : H → Run) := (univ.filter fun j => (r j).toll = 1).card
def occupied (r : H → Run) (i : ℕ) := ∃ j, ((r j).atSlot i).central=true
def retained (r : H → Run) :=
  occupied r 0 ∧ (∀ i ∈ Icc 1 3, occupied r i) ∧ (∃ j, ((r j).atSlot 3).live=true)

variable (models : ∀ j, Models (p j) (fromRoute v) (4*b.val) (r j))
include models

theorem chargeLe (z : H → Fin (radix b.val)) :
    (directionFrame p (fromRoute v) b.val z).added ≤ arrivals r := by
  rw [directionFrame,fromEq]
  change Contacts.charge (paths p) (fromRoute v) (4*b.val) ≤ arrivals r
  refine (Nat.sub_le _ _).trans ?_
  rw [labels,arrivals,card_eq_sum_ones,sum_filter]
  refine sum_le_sum fun j _ => ?_
  unfold flag
  split
  · rename_i h
    have e := (eventUsed p (fromRoute v) models j).mp h
    have m := incomingRuns e.1 (mt (current (fromRoute v) b.val (models j)).1.mpr e.2)
    rw [if_pos m]
  exact Nat.zero_le _

omit [Fintype H] [DecidableEq H] in
theorem physical (i : ℕ) (hi : i < 4) :
    occupied r i ↔ liveAt p (fromRoute v) (4*b.val+i) := by
  unfold occupied liveAt
  apply exists_congr
  intro j
  rw [←(models j).2 i hi,sameCenter]

omit [Fintype H] [DecidableEq H] in
theorem keepIff : retained r ↔
    liveAt p (fromRoute v) (4*b.val) ∧ ¬ darkSpot p (fromRoute v) b.val ∧
    liveAt p (fromRoute v) (4*(b.val+1)) := by
  have hh : (∃ j, ((r j).atSlot 3).live=true) ↔
      liveAt p (fromRoute v) (4*(b.val+1)) := by
    unfold liveAt
    apply exists_congr
    intro j
    rw [←(models j).2 3 (by decide),carry,sameCenter]
    rw [show 4*b.val+(3+1) = 4*(b.val+1) by omega]
  have z := physical models 0 (by decide)
  rw [Nat.add_zero] at z
  unfold retained darkSpot
  rw [z,hh]
  have hc (i : ℕ) (h : i ∈ Icc 1 3) := physical models i (by have := mem_Icc.mp h;omega)
  simp only [not_exists,not_and,not_not]
  exact and_congr_right fun _ => and_congr (forall_congr' fun i =>
    forall_congr' fun h => hc i h) Iff.rfl

-- Only the uninterrupted case takes a shifted continuation. The lane-zero
-- branch and every disconnected case take exactly one plain continuation.
def row (b : ℕ) (r : H → Run) (z : H → Fin (radix b)) (i : ℕ) (V : ℕ → ℚ) :=
  if i = 0 ∨ ¬retained r then
    (Frame.outcome b r z : ℚ) / radix b * V 0
  else ∑ j ∈ range 12, (bin (radix b) (Frame.outcome b r z) j : ℚ) /
    (radix b * 2048) * V (Lanes.nextLane i j (arrivals r))

theorem debitRow (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (z : H → Fin (radix b.val)) (i : ℕ) :
    debit p v b i z m d x ≤ row b.val r z i (balance p v m d x (b.val+1)) := by
  have f := frameValue p v models z
  have e : (directionFrame p (fromRoute v) b.val z).r=radix b.val := rfl
  rw [row]
  split
  · have h := debitLinear p v b i z hm hd hx
    rwa [Lanes.frac,f,e] at h
  rename_i h
  have l := (keepIff models).mp (not_not.mp (not_or.mp h).2)
  have a := debitFine p v b i z hm hd hx (not_or.mp h).1 l.1 l.2.1
  simp only [Lanes.splitMass,f,e] at a
  refine a.trans (sum_le_sum fun j _ => ?_)
  exact mul_le_mul_of_nonneg_left (balanceAnti hm hd hx _ _ _ (by
    have := chargeLe models z
    unfold Lanes.nextLane
    omega)) (by positivity)

#print axioms debitRow
#print axioms keepIff
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
