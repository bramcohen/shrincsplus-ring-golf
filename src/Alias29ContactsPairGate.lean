import Alias29ContactsPairVisible
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {w : Window} (p : Palette b g w)

def gate (u b : ℕ) (d : Bool) (a t : ℕ) : ℚ :=
  if a=4 then startRate u b else enter a (if d then 2 else 0) t / (4096:ℚ)

def boostSpare (w : Window) (d : Bool) := w.z=4 ∨ (w.y=4 ∧ d=true)
def spareGate (w : Window) (u b : ℕ) (d : Bool) : ℚ :=
  if boostSpare w d then 1/2048 else startRate u b

def allowance (p : Palette b g w) (u : ℕ) (d : Bool) (j : H) :=
  p.assign 0 0 (gate u b d 2) (gate u b d 3) (spareGate w u b d) j

theorem monoEnter (a s i j : ℕ) (h : a=2 ∨ a=3) (l : i  ≤  j) (u : j  ≤  4) :
    enter a s i  ≤  enter a s j := by
  rcases h with rfl|rfl <;> unfold enter <;> split_ifs <;> omega

theorem smallStart (hu : Width u) (hb : b<11) : startRate u b  ≤  1/2048 := by
  interval_cases b <;> rcases hu with rfl|rfl|rfl <;> norm_num [startRate,num,den]

theorem gateLimit (hu : Width u) (hb : b<11) (d : Bool) (j : H) :
    sideRate (g j) u b (some d)  ≤  allowance p u d j := by
  have v := p.h.reach.1 j
  have y := smallStart hu hb
  have t := (legalAge v).1
  have e : sideRate (g j) u b (some d)  ≤  gate u b d (ageAt b (g j)) (badge (g j)) := by
    rw [sideRate]
    split
    · rename_i z;rw [t.mpr z];norm_num [gate,enter]
    rename_i z
    have l := tariffRate hu hb v (if d then 2 else 0)
    simpa only [gate,tariff,if_neg (mt t.mp z)] using l
  refine e.trans (p.dominate (gate u b d) (spareGate w u b d) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j)
  · intro a ha i k _ l h
    unfold gate
    simp only [if_neg (show a ≠ 4 by omega)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (monoEnter _ _ _ _ ha l h)) (by norm_num)
  · intro i;norm_num [gate,enter]
  · intro i;norm_num [gate,enter]
  · intro i;constructor <;> cases d <;> norm_num [gate,spareGate,enter] <;> (try split_ifs) <;> linarith
  · unfold spareGate startRate;split <;> positivity
  · cases d <;> norm_num [gate,enter]
  · intro h;cases d
    · norm_num [gate,enter];unfold spareGate startRate;split <;> positivity
    norm_num [spareGate,gate,boostSpare,h,enter]
  intro h;cases d <;> norm_num [spareGate,gate,boostSpare,h,enter]
#print axioms gateLimit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
