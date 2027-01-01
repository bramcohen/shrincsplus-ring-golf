import HeavyStageNormal2752
import HeavyMiddlePrice2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

structure Entry where
  fromState : State
  toState : State
  count : Fin 15
deriving DecidableEq, Fintype

def test (k : Fin 3) (z : Fin 11) (l : Entry) :=
  if z.val < 9 then
    l.fromState.1.val + l.count.val - l.toState.1.val -
      (if k.val = 0 ∧ z.val = 0 then 2 else 0)
  else 0

structure Rates where
  plain : Fin 11 → Entry → ℚ
  change : Fin 11 → Entry → ℚ
  normal : ℚ
  guard : Bool → Fin 34 → ℚ
  hp : ∀ z l, 0 ≤ plain z l
  hc : ∀ z l, 0 ≤ change z l
  hn : 0 ≤ normal

def action (p : Rates) (j : ℕ) (z : Fin 11) (l : Entry) : Block State :=
  let b : Block State :=
    ⟨fun i t => if i = l.fromState ∧ t = l.toState then p.plain z l else 0,
     fun i t => if i = l.fromState ∧ t = l.toState then p.change z l else 0⟩
  if z.val = (j+1)/4 then withNormal p.normal b else b

theorem action_good (p : Rates) (j : ℕ) (z : Fin 11) (l : Entry) :
    Good (action p j z l) := by
  intro i t
  by_cases a : i = l.fromState ∧ t = l.toState <;>
    by_cases b : z.val = (j+1)/4 <;>
    simp [action,withNormal,a,b,p.hp,p.hc,add_nonneg (p.hc z l) (mul_nonneg p.hn (p.hp z l))]

def schedule (k : Fin 3) (j : ℕ) (p : Rates) : Schedule Entry where
  stages z l := ⟨test k z l, action p j z l⟩
  good z l := action_good p j z l
  guard := p.guard

def earlyIndex (b : Fin 9) : Fin 11 := ⟨b.val,by omega⟩

variable {q : ℕ}

def reflects (k : Fin 3) (a : Bucket q) (r : Ticket) (f : Fin 11 → Entry) : Prop :=
  ∀ b : Fin 9,
    let l := f (earlyIndex b)
    l.fromState.1.val = entering (physical k q) a r b ∧
    l.count.val = arrivals (physical k q) a r b ∧
    l.toState.1.val = survivors k a r b

theorem peak_eq (k : Fin 3) (a : Bucket q) (r : Ticket) (f : Fin 11 → Entry)
    (track : reflects k a r f) (j : ℕ) (p : Rates) :
    maximum (schedule k j p).stages f = peak k a r (survivors k a r) := by
  have eq (b : Fin 9) :
      ((schedule k j p).stages (earlyIndex b) (f (earlyIndex b))).test =
      adjusted k a r b (survivors k a r b) := by
    obtain ⟨h,g,t⟩ := track b
    change test k (earlyIndex b) (f (earlyIndex b)) = _
    rw [test,if_pos (show (earlyIndex b).val < 9 from b.isLt),h,g,t]
    rfl
  apply le_antisymm
  · rw [maximum_le]
    intro z
    by_cases h : z.val < 9
    · let b : Fin 9 := ⟨z.val,h⟩
      change ((schedule k j p).stages (earlyIndex b) (f (earlyIndex b))).test ≤ _
      rw [eq]
      exact (peak_le k a r (survivors k a r) _).mp le_rfl b
    · change test k z (f z) ≤ _
      rw [test,if_neg h]
      exact Nat.zero_le _
  · rw [peak_le]
    intro b
    rw [← eq]
    exact (maximum_le (schedule k j p).stages f _).mp le_rfl (earlyIndex b)

#print axioms action_good
#print axioms peak_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
