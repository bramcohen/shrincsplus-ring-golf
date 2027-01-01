import Uniform2752InteriorJointTermImage
import Uniform2752InteriorJointRecordMean
import Uniform2752InteriorJointDateExpansion

/-! JointTermImage2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ}

variable {J : Type} [Fintype J]

theorem startSum (k : Fin 3) (I : Finset (Fin q)) (g : J → Draw q) :
    startMean k I (fun a r => ∑ j, g j a r) = ∑ j, startMean k I (g j) := by
  unfold startMean
  rw [← Sites.avgSumObs (fun j => atStart k I (g j))]
  apply congrArg avg
  funext r
  unfold atStart
  conv_rhs => rw [← sum_div,sum_comm]
  refine congrArg (· / _) (sum_congr rfl fun x _ => ?_)
  exact Sites.avgSumObs (fun j y => g j ((splitStarts k q).symm (x,y)) r)

def groupDraw {Ω : Type} (enc : Bucket q → Ticket → J → Ω)
    (p : Bucket q → Ticket → J → ℚ) (x : Ω) : Draw q :=
  fun a r => ∑ j, if enc a r j = x then p a r j else 0

theorem groupTotal {Ω : Type} [Fintype Ω] (enc : Bucket q → Ticket → J → Ω)
    (p : Bucket q → Ticket → J → ℚ) (a : Bucket q) (r : Ticket) :
    ∑ x, groupDraw enc p x a r = ∑ j, p a r j := by
  unfold groupDraw
  rw [sum_comm]
  simp

theorem groupSupport {Ω : Type} (enc : Bucket q → Ticket → J → Ω)
    (p : Bucket q → Ticket → J → ℚ) (a : Bucket q) (r : Ticket)
    (inj : ∀ i j, p a r i ≠ 0 → p a r j ≠ 0 → enc a r i = enc a r j → i = j)
    (x : Ω) (nz : groupDraw enc p x a r ≠ 0) :
    ∃ i, enc a r i = x ∧ p a r i ≠ 0 ∧ groupDraw enc p x a r = p a r i := by
  unfold groupDraw at nz ⊢
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero nz
  have e : enc a r i = x := by by_contra h; exact hi (if_neg h)
  rw [if_pos e] at hi
  refine ⟨i,e,hi,?_⟩
  rw [sum_eq_single_of_mem i (mem_univ _) (by
    intro j _ ne
    split
    · rename_i eq
      by_contra h
      exact ne (inj j i h hi (eq.trans e.symm))
    · rfl),if_pos e]

#print axioms startSum
#print axioms groupTotal
#print axioms groupSupport
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
