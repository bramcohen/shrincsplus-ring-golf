import HeavyStagePeak2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

open _root_.Uniform2752.Spill (hits)
attribute [local irreducible] Finset.univ
set_option maxRecDepth 12000

variable {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)

def number (z : ℕ) :=
  (hits (fun _ => visit k (4*z) ((Event.path k r).site (4*z))) a).card

def arrived (z : Fin 11) := (hits ((physical k q).edge r z) a).card

theorem number_bound (h : allowed (physical k q) a r) (z : ℕ) (hz : z ≤ 11) :
    number k a r z < 34 := by
  match z with
  | 0 => exact Nat.lt_of_not_ge fun bad => h (Or.inl bad)
  | 1 =>
    have small : number k a r 1 < 19 := Nat.lt_of_not_ge fun bad => h (.inr (.inl bad))
    exact lt_trans small (by decide)
  | i+2 =>
    have small : (hits ((physical k q).center r ⟨i,by omega⟩) a).card < 13 :=
      Nat.lt_of_not_ge fun bad => h (.inr (.inr (.inl ⟨⟨i,by omega⟩,bad⟩)))
    unfold number
    rw [show 4*(i+2) = 8+4*i by omega]
    exact lt_trans small (by decide)

theorem arrived_bound (h : allowed (physical k q) a r) (z : Fin 11) :
    arrived k a r z < 15 := Nat.lt_of_not_ge fun bad => h (.inr (.inr (.inr ⟨z,bad⟩)))

def centralMiss (t : ℕ) : Prop :=
  ∀ l, (Event.path k (a l)).site t = (Event.path k r).site t →
    (Event.path k (a l)).dir t = (Event.path k r).dir t ∧
    Event.digits (a l) t < Event.digits r t

def flag (j : ℕ) : ℕ → Fin 8
  | 0 => 0
  | z+1 =>
    let seen := ∃ i : Fin 4, j < 4*z+i.val ∧ 4*z+i.val ≤ 35 ∧ centralMiss k a r (4*z+i.val)
    ⟨(2*(flag j z).val + if seen then 1 else 0)%8, Nat.mod_lt _ (by decide)⟩

def boundaryState (j z : ℕ) : State :=
  (⟨number k a r z % 34,Nat.mod_lt _ (by decide)⟩,flag k a r j z)

def physicalPath (j : ℕ) (z : Fin 11) : Entry :=
  ⟨boundaryState k a r j z.val,boundaryState k a r j (z.val+1),
    ⟨arrived k a r z % 15,Nat.mod_lt _ (by decide)⟩⟩

theorem center_number (b : Fin 9) (i : ℕ) :
    number k a r (b.val+i) = (centers k a r b (4*i)).card := by
  unfold number
  rw [Nat.mul_add]
  simp only [hits,visit,centers,centralLabels,mem_filter,mem_univ,true_and]

theorem physical_reflects (h : allowed (physical k q) a r) (j : ℕ) :
    reflects k a r (physicalPath k a r j) := by
  intro b
  refine ⟨?_,?_,?_⟩
  · change number k a r b.val % 34 = _
    rw [Nat.mod_eq_of_lt (number_bound k a r h b.val (by omega)),entering_eq]
    exact center_number k a r b 0
  · exact Nat.mod_eq_of_lt (arrived_bound k a r h (earlyIndex b))
  · change number k a r (b.val+1) % 34 = _
    rw [Nat.mod_eq_of_lt (number_bound k a r h (b.val+1) (by omega))]
    exact center_number k a r b 1

#print axioms number_bound
#print axioms arrived_bound
#print axioms center_number
#print axioms physical_reflects
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
