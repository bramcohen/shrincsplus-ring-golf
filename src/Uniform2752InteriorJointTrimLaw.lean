import Uniform2752InteriorJointRankLaw

/-! JointTrimLaw2752. -/
namespace Uniform2752InteriorBandCore.Exact
open Short2755.Primary.RootGame.Alias29.Paths
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

def tableObs (b : ℕ) (M : MaskIn) (c m : ℕ) (t : Fin (radix b)) : Obs :=
  let P := digitObs b t
  pairObs (pairObs (pairObs (fun F => F (15,0,1))
    (repeatObs (P M.force) (forced M))) (repeatObs (P 0) c))
    (repeatObs (choicesObs M P (List.range 4) (fun _ => 0)) m)

theorem tableLaw (b : ℕ) (M : MaskIn) (c m : ℕ) (t : Fin (radix b)) :
    Represents (tableObs b M c m t) (block M (rankToken b t) 1 c m)
      (((radix b : ℚ)*16)^(forced M+c+m)) := by
  have init : Represents (fun F => F (15,0,1)) [(15,0,1)] 1 := by intro F; simp
  have choices := choicesLaw M _ _ _ (digitLaw b t)
  have h := ((init.crossed ((digitLaw b t M.force).repeated (forced M))).crossed
    ((digitLaw b t 0).repeated c)).crossed (choices.repeated m)
  rw [one_mul,← pow_add,← pow_add] at h
  exact h

def cutTest (n : ℕ) (F : Atom → ℚ) (x : Atom) := if x.2.1 ≤ n then F x else 0

theorem trimTest (n : ℕ) (F : Atom → ℚ) (xs : List Atom) :
    (xs.map (cutTest n F)).sum = ((trim n xs).map F).sum := by
  unfold trim
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x.2.1 ≤ n <;> simp [cutTest,h,← ih]

theorem trimLaw (b : ℕ) (M : MaskIn) (c m : ℕ) :
    Represents (fun F => avg fun t => tableObs b M c m t (cutTest M.after F))
      (trim M.after ((List.finRange (radix b)).flatMap
        (fun t => block M (rankToken b t) 1 c m)))
      ((radix b : ℚ) * ((radix b : ℚ)*16)^(forced M+c+m)) := by
  intro F
  rw [← trimTest,mul_comm (radix b : ℚ) _,mul_assoc,finScale (limits b).1]
  exact listScale _ _ _ _ (fun t => tableLaw b M c m t (cutTest M.after F))

#print axioms tableLaw
#print axioms trimTest
#print axioms trimLaw
end
end Uniform2752InteriorBandCore.Exact
