import Alias29ContactsPairVisible
import Alias29ContactsPairOrdered
import Alias29ContactsPairGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status} {w : Window}

def fictive (a t : ℕ) := Status.released (11-a) 0 t true
def reserveStatus (w : Window) : Status := if w.z=4 then fictive 3 1 else .pending
def surrogate (p : Palette 11 g w) (j : H) :=
  p.assign Status.centered (fictive 1 1) (fictive 2) (fictive 3) (reserveStatus w) j

theorem guardMono (a i j : ℕ) (h : a=2 ∨ a=3) (l : 1 ≤ i) (t : i ≤ j) (m : j ≤ 4) :
    guard a i ≤ guard a j := by
  rcases h with rfl|rfl <;> unfold guard <;> split_ifs <;> omega

def pairNum (a t : ℕ) := enter a 0 t
def chargeAt (f : ℕ → ℕ → ℕ) (a t : ℕ) := (f a t:ℚ)/2048

variable (p : Palette 11 g w)
theorem sameLive (j : H) : (surrogate p j).live = (g j).live := by
  have v := (legalAge (p.h.reach.1 j)).1
  unfold surrogate Palette.assign
  by_cases h : j∈atAge 11 g 0
  · rw [if_pos h,v.mp (mem_filter.mp h).2];rfl
  have e : (g j).live=false := Bool.eq_false_iff.mpr fun t => h (mem_filter.mpr ⟨mem_univ _,v.mpr t⟩)
  rw [if_neg h,e];unfold reserveStatus;split_ifs <;> rfl

theorem pairHigher (j : H) :
    (g j).pairRate ≤ (surrogate p j).pairRate := by
  let v : ℚ := if w.z=4 then 2/2048 else 1/2048
  have z : (g j).pairRate = chargeAt pairNum (ageAt 11 (g j)) (badge (g j)) := by
    rw [terminalPair (p.h.reach.1 j)]
    split
    · rename_i l;rw [l];norm_num [chargeAt,pairNum,enter]
    rfl
  rw [z]
  refine le_trans (p.dominate (chargeAt pairNum) v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j) ?_
  · intro a h i t _ l d
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ)≤2048)
    exact Nat.cast_le.mpr (monoEnter a 0 i t h l d)
  · intro;norm_num [chargeAt,pairNum,enter]
  · intro;norm_num [chargeAt,pairNum,enter]
  · intro;unfold v;split <;> norm_num [chargeAt,pairNum,enter]
  · unfold v;split <;> norm_num
  · norm_num [chargeAt,pairNum,enter]
  · intro;unfold v;split <;> norm_num [chargeAt,pairNum,enter]
  · intro h;norm_num [v,h,chargeAt,pairNum,enter]
  unfold surrogate Palette.assign v reserveStatus
  split_ifs <;> norm_num [chargeAt,pairNum,fictive,Status.pairRate,premium,enter]

theorem guardHigher (j : H) :
    (g j).guardRate ≤ (surrogate p j).guardRate := by
  let v : ℚ := if w.z=4 then 4/2048 else 1/2048
  rw [terminalGuard (p.h.reach.1 j)]
  refine le_trans (p.dominate (chargeAt guard) v ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j) ?_
  · intro a h i t e l d
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (guardMono a i t h e l d)) (by norm_num : (0:ℚ)≤2048)
  · intro;norm_num [chargeAt,guard]
  · intro;norm_num [chargeAt,guard]
  · intro;unfold v;split <;> norm_num [chargeAt,guard]
  · unfold v;split <;> norm_num
  · norm_num [chargeAt,guard]
  · intro;unfold v;split <;> norm_num [chargeAt,guard]
  · intro h;norm_num [v,h,chargeAt,guard]
  unfold surrogate Palette.assign v reserveStatus
  split_ifs <;> norm_num [chargeAt,fictive,Status.guardRate,premium,guard]
#print axioms pairHigher
#print axioms guardHigher
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
