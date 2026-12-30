import SourceTicketRelation2752
import SourceTicketSupport2752
/-! SourceLean2752.md, Relational induction for rear tickets. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option autoImplicit false
namespace MenuDP
namespace Fresh

def Ordinary (x y : Tickets) := x = y ∧ ∀ s j, x 0 s j = 0

theorem compatible : Compatible Ordinary := by
  constructor
  · intro U f g h
    refine ⟨Finset.sum_congr rfl (fun i hi => (h i hi).1),?_⟩
    intro s j
    simp only [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i hi => (h i hi).2 s j)
  · intro b x y h
    exact ⟨congrArg (chargeN b) h.1,fun s j => by simp [chargeN,h.2 s j]⟩

def steady (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) : NOp :=
  if C.Nonempty then push (fun _ => cif (rateTicket q big C 1)) else fun _ => 0

theorem step (q : ℕ) (big : Bool) (C : Finset Wide.Ticket)
    (x y : Tickets) (h : Ordinary x y) :
    Ordinary (lateI q big C x) (steady q big C y) := by
  obtain ⟨rfl,empty⟩ := h
  unfold lateI steady
  by_cases live : C.Nonempty
  · simp only [if_pos live]
    refine ⟨?_,fun _ _ => rfl⟩
    funext n s j
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => simp [push,empty]
      | succ n => simp only [push,rateTicket,Nat.succ_ne_zero,if_false]
  · simp only [if_neg live]
    exact ⟨rfl,fun _ _ => rfl⟩

def tailPart (x : Tickets) : Tickets := fun n s j => if n = 0 then 0 else x n s j

theorem decompose (x : Tickets) (hx : Triangular x) :
    x = chargeN (x 0 0 0) oneTicket + tailPart x := by
  funext n s j
  by_cases hn : n = 0
  · subst n
    by_cases h : s = 0 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := h
      simp [oneTicket,chargeN,tailPart]
    · have z := hx 0 s j (by omega)
      simp [oneTicket,chargeN,tailPart,h,z]
  · simp [oneTicket,chargeN,tailPart,hn]

theorem rear (q : ℕ) (big : Bool) (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (l : List (Fin 4)) (x : Tickets) (hx : Triangular x) :
    iLayer J due rule n M (lateI q big) x l =
      chargeN (x 0 0 0) (iLayer J due rule n M (lateI q big) oneTicket l) +
        iLayer J due rule n M (steady q big) (tailPart x) l := by
  let f := fun z => iLayer J due rule n M (lateI q big) z l
  have lin : PreservesAdd f :=
    PreservesAdd.layer J due rule n M _ (PreservesAdd.late q big) l
  have same := compatible.layer J due rule n M _ _ (step q big)
    (show Ordinary (tailPart x) (tailPart x) from ⟨rfl,fun _ _ => rfl⟩) l
  exact (congrArg f (decompose x hx)).trans ((lin _ _).trans
    (congrArg₂ (· + ·) (PreservesAdd.scalar lin _ _) same.1))

#print axioms compatible
#print axioms step
#print axioms decompose
#print axioms rear
end Fresh
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
