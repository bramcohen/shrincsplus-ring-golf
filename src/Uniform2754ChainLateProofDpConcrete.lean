import Uniform2754ChainLateProofDpPoolBill

/-! Replace each anonymous pool with its actual inactive lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {n : ℕ} (j t : ℕ) (rate : ℕ → ℕ → Bool → ℚ)
    (h : Hist) (i mode : ℕ) (f : Output → ℚ)
    (P : ℕ → Finset (Fin n)) (E : Finset (Fin n))

def directLanes (a : ℕ) :=
  let s := joined i mode
  ∑ l ∈ P a, directBill (laneRate rate a E t 2049 l) (laneRate rate a E t 1024 l)
    (rebated j (base j) t h.flags && !h.pending)
    (f (out j t h s a false h.pending true 3))
    (f (out j t h s a false true true 0))
    (f (out j t h (s+1) a false h.pending true 1))

def pairLanes (a c : ℕ) :=
  (∑ l ∈ P a, ∑ q ∈ (P c).erase l, laneRate rate a E (t+1) 1024 l *
      laneRate rate c E (t+1) 1023 q) *
    f (out j t h (joined i mode) (a+c) true h.pending true 3)

def laneChoices :=
  noFresh j t h i mode f +
  ∑ a ∈ range 2, if (P a).card = 0 then 0 else
    (if a = 1 || 9 ≤ ageAt j t then directLanes j t rate h i mode f P E a else 0) +
    if i = h.live && (a = 1 || 8 ≤ ageAt j t) then
      ∑ c ∈ range 2, if (c = 1 || 8 ≤ ageAt j t) && (if a = c then 1 else 0) < (P c).card then
        pairLanes j t rate h i mode f P E a c else 0
    else 0

structure Pools (coarse : Bool) : Prop where
  size : ∀ a, (P a).card = picks n j t h a
  fit : ∀ a, Fits j t coarse h a (P a) E
  erase : ∀ a < 2, ∀ c < 2, ∀ l ∈ P a, ((P c).erase l).card =
    picks n j t h c - (if a = c then 1 else 0)

theorem lane_choices_le {coarse : Bool} (p : Pools j t h P E coarse)
    (hr : ∀ u d v, 0 ≤ rate u d v) (mono : ∀ u d, rate u d true ≤ rate u d false)
    (nn : ∀ o, 0 ≤ f o) :
    laneChoices j t rate h i mode f P E ≤ choices n j t coarse rate h i mode f := by
  unfold laneChoices choices
  apply add_le_add le_rfl
  apply sum_le_sum
  intro a ha
  rw [p.size]
  split
  · exact le_rfl
  apply add_le_add
  · by_cases age : a = 1 ∨ 9 ≤ ageAt j t
    · simp only [Bool.or_eq_true,decide_eq_true_eq,age,if_true]
      exact (p.fit a).direct i mode mono (p.size a) age nn
    · simp only [directChoices,Bool.or_eq_true,decide_eq_true_eq,age,if_false,le_refl]
  · split
    · apply sum_le_sum
      intro c hc
      rw [p.size]
      by_cases ok : (c = 1 ∨ 8 ≤ ageAt j t) ∧ (if a = c then 1 else 0) < picks n j t h c
      · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,ok]
        exact (p.fit a).pair i mode (p.fit c) hr mono (p.size a)
          (p.erase a (mem_range.mp ha) c (mem_range.mp hc)) ok.1 ok.2 nn
      · simp only [pairChoices,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,ok,if_false,le_refl]
    · exact le_rfl

#print axioms lane_choices_le
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
