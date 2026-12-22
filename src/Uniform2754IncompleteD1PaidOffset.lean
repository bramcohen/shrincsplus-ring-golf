import Uniform2754IncompleteD1FeePos
import Uniform2754IncompleteD1WaitingGap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j} {x : Ticket}
variable {y : Fin n → Ticket} {b : Trace n j} {i : Fin n} {c : Choice n}
variable {e : Frame.Exposure k t u} {z : TurnCase n} {F : Fin n → ℕ}

def award (p : Option (WaitingPair n)) (c : Choice n) :=
  match p with
  | none => singlePick c
  | some w => some w.outer

def coversGap (fee : ℕ) (disc : Bool) (pick : Option (Fin n)) (i : Fin n) (d : ℤ) :=
  fee = priorFee d ∨ (fee = 1 ∧ disc = true ∧ pick = some i ∧ 2 ≤ d.natAbs)

theorem directFeeGap (p : Option (WaitingPair n)) (disc bit visit far : Bool)
    (i : Fin n) (nz : directLift bit visit far ≠ 0) :
    coversGap (singleFee (disc && !p.isSome) visit far) disc
      (award p (.single i visit far)) i (directLift bit visit far) := by
  have size := direct_size bit visit far
  unfold coversGap priorFee
  rw [size]
  cases visit <;> cases far
  · simp [directLift] at nz
  · cases p <;> cases disc <;> simp [award,singlePick,singleFee]
  · simp [singleFee]
  simp [singleFee]

theorem singleGap (F : Fin n → ℕ) (m : matchesChoice k t x y b c)
    (single : i ∈ singles b t) (nz : gap k x (y i) (t+1) ≠ 0) :
    coversGap (updatedFees e z c F i) (turnDiscount e) (award e.waiting c) i
      (gap k x (y i) (t+1)) := by
  obtain ⟨v,h⟩ := singles_iff.mp single
  cases c with
  | idle =>
    have eq : atTime b t = none := m
    simp [eq] at h
  | pair l o =>
    obtain ⟨p,eq,_⟩ := m
    simp [eq] at h
  | single l visit far =>
    obtain ⟨eq,_,_,lift⟩ := m
    rw [eq] at h
    simp only [Option.some.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
    obtain ⟨hl,hv⟩ := h
    subst i v
    have small : (directLift (Event.turn x t) visit far).natAbs ≤ 4 := by
      rw [direct_size]
      split_ifs <;> decide
    rw [gap_eq small lift] at nz ⊢
    rw [updatedFees,choiceFees,replaceFee,if_pos rfl,e.status]
    exact directFeeGap _ _ _ _ _ _ nz

#print axioms singleGap
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
