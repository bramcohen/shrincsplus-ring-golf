import Alias29ContactsJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace Stage
/-- Age 0 is center, 1..3 are recent exits, 4 includes all older histories. -/
def age (b : ℕ) : Stage → ℕ
  | centered => 0
  | pending => 4
  | released a _ _ _ => min 4 (b-a)
def tagged : Stage → Bool
  | released _ _ _ m => m
  | _ => false
def past (b : ℕ) : Stage → Prop
  | released a _ _ _ => a < b
  | _ => True
theorem shifted {g : Stage} {b : ℕ} (h : g.past b) (c : g.live=false) :
    g.age (b+1) = min 4 (g.age b + 1) := by
  cases g <;> simp only [age,past,live,Bool.true_eq_false] at * <;> omega
theorem atZero {g : Stage} {b : ℕ} (h : g.past b) :
    g.age b = 0 ↔ g.live=true := by
  cases g <;> simp [age,past,live] at * <;> omega

def price (u b age : ℕ) (tag late : Bool) : ℚ :=
  if age=0 then 1 else if age=1 ∨ (age=2 ∧ late=false) then 0 else
  if age<4 then if tag then 1/1024 else 1/2048 else startRate u b

def tail (age : ℕ) (tag : Bool) : ℚ :=
  if age<3 then 0 else if age=3 then if tag then 1/256 else 1/512 else 1/2048

theorem casesRate {u b : ℕ} (hu : Width u) : startRate u b ≤ 1/2048 ∧
    (4 ≤ b → 1/4096 ≤ startRate u b) := by
  by_cases k : 4 < b
  · rw [startRate,num,den]
    split_ifs <;> first | omega | norm_num
  interval_cases b <;> rcases hu with rfl|rfl|rfl <;> norm_num [startRate,num,den]

theorem rateBound {u b i : ℕ} {g : Stage} (hu : Width u) (h : g.past b) :
    g.rate u b i ≤ price u b (g.age b) g.tagged (decide (2 ≤ i)) := by
  cases g with
  | centered | pending => simp [rate,price,age]
  | released a j wide mark =>
    change a < b at h
    by_cases k : 4 ≤ b-a
    · have l := (casesRate (b:=b) hu).2 (by omega)
      simpa [rate,age,price,incomingRate,min_eq_left k,show ¬b-a ≤ 1 by omega,
        show b-a ≠ 2 by omega,show ¬b-a ≤ 3 by omega] using l
    have e : b-a=1 ∨ b-a=2 ∨ b-a=3 := by omega
    rcases e with e|e|e <;> cases mark <;> by_cases m : i<2 <;>
      norm_num [rate,age,price,incomingRate,e,tagged,m,show (2 ≤ i) ↔ ¬ i<2 by omega]

theorem tailBound {g : Stage} :
    g.guardRate ≤ tail (g.age 11) g.tagged := by
  cases g with
  | centered | pending => norm_num [guardRate,tail,age]
  | released a j wide m =>
    have e : 11-a≤2 ∨ 11-a=3 ∨ 4 ≤ 11-a := by omega
    rcases e with e|e|e <;> cases m <;> unfold guardRate tail <;>
      simp only [terminalRate,age,tagged] <;> split_ifs <;> first | omega | norm_num

end Stage

variable {H : Type} [Fintype H] [DecidableEq H]

def group (b n : ℕ) (g : H → Stage) := univ.filter fun j => (g j).age b = n
def marks (b n : ℕ) (g : H → Stage) := (group b n g).filter fun j => (g j).tagged

structure Overlay (b : ℕ) (g : H → Stage) where
  z : Finset H
  tag : Finset H
  past : ∀ j, (g j).past b
  recent : group b 3 g ⊆ z
  older : ∀ j ∈ z, 3 ≤ (g j).age b
  paid : marks b 3 g ⊆ tag
  member : tag ⊆ z
  oneX : (marks b 1 g).card ≤ 1
  oneY : (marks b 2 g).card ≤ 1
  oneZ : tag.card ≤ 1

namespace Overlay
variable {b : ℕ} {g : H → Stage}
def bin (o : Overlay b g) (j : H) := if j ∈ o.z then 3 else (g j).age b
def tagAt (o : Overlay b g) (j : H) := if j ∈ o.z then decide (j ∈ o.tag) else (g j).tagged

theorem channel {u : ℕ} (hu : Width u) (o : Overlay b g) (j : H) (i : ℕ) :
    (g j).rate u b i ≤ Stage.price u b (o.bin j) (o.tagAt j) (decide (2 ≤ i)) := by
  refine (Stage.rateBound hu (o.past j)).trans ?_
  by_cases h : j ∈ o.z
  · rw [bin,tagAt,if_pos h,if_pos h]
    have a := o.older j h
    by_cases e : (g j).age b = 3
    · have m : (g j).tagged = true → j ∈ o.tag := fun z => o.paid (by simp [marks,group,e,z])
      cases f : (g j).tagged
      · rw [e];by_cases z : j ∈ o.tag <;> norm_num [Stage.price,z]
      · rw [e,decide_eq_true (m f)]
    have p := (Stage.casesRate (b:=b) hu).1
    simp only [Stage.price,show (g j).age b ≠ 0 by omega,show (g j).age b ≠ 1 by omega,
      show (g j).age b ≠ 2 by omega,show ¬(g j).age b < 4 by omega]
    split_ifs <;> first | omega | linarith
  simp [bin,tagAt,h]


theorem endpoint (o : Overlay 11 g) (j : H) :
    (g j).guardRate ≤ Stage.tail (o.bin j) (o.tagAt j) := by
  refine Stage.tailBound.trans ?_
  by_cases h : j ∈ o.z
  · rw [bin,tagAt,if_pos h,if_pos h]
    have a := o.older j h
    by_cases e : (g j).age 11 = 3
    · have m : (g j).tagged = true → j ∈ o.tag := fun z => o.paid (by simp [marks,group,e,z])
      cases f : (g j).tagged
      · rw [e];by_cases z : j ∈ o.tag <;> norm_num [Stage.tail,z]
      · rw [e,decide_eq_true (m f)]
    by_cases z : j ∈ o.tag <;>
      norm_num [Stage.tail,show ¬(g j).age 11 < 3 by omega,e,z]
  simp [bin,tagAt,h]

end Overlay
#print axioms Overlay.channel
#print axioms Overlay.endpoint
#print axioms Stage.atZero
end Short2755.Primary.RootGame.Alias29.Reentry
