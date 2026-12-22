import Uniform2754IncompleteD1LaneCover
import Uniform2754IncompleteD1ActivationFactors

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {r : Row} {s : State} {V : Frame n j → Prop}
variable {w : ℚ} {D : Bool → Demand n j}

theorem childCover.bits (cost : Bool → Budget) (each : ∀ b, childCover t V (D b)
    (fun f => w * cost b f)) :
    childCover t V (fun x y tr => ∃ b, D b x y tr)
      (fun f => w * (([false,true].map fun b => cost b f).sum)) := by
  refine ((each false).add (each true)).weaken ?_ ?_
  · rintro x y tr ⟨b,h⟩
    cases b
    · exact .inl h
    exact .inr h
  intro f _
  simp [mul_add]

theorem childCover.branch (P : Prop) [Decidable P] {D : Demand n j} (cost : Budget)
    (h : P → childCover t V D (fun f => w * cost f)) :
    childCover t V (fun x y b => P ∧ D x y b) (fun f => w * if P then cost f else 0) := by
  refine (childCover.guard P h).weaken (fun _ _ _ h => h) ?_
  intro f _
  split <;> simp

variable (price : Price) (m : Marks) (i next mode : ℕ) (a : Bool)

theorem activationCover {single : Demand n j}
    (direct : childCover t V single (fun f => w * directPart price r t f s m next a))
    (pair : i = s.center → oldEnough r t a 8 = true → ∀ b, childCover t V (D b)
      (fun f => w * doublePart price r t f s m next a b)) :
    childCover t V (fun x y tr => single x y tr ∨
      ((i == s.center && oldEnough r t a 8) = true ∧ ∃ b, D b x y tr))
      (fun f => w * activationPart price r t f s m i next a) := by
  have both := childCover.branch (t:=t) (V:=V) (w:=w)
    ((i == s.center && oldEnough r t a 8) = true) (D:=fun x y tr => ∃ b, D b x y tr)
    (fun f => ([false,true].map fun b => doublePart price r t f s m next a b).sum)
    (fun e => by
      simp only [Bool.and_eq_true,beq_iff_eq] at e
      exact childCover.bits (fun b f => doublePart price r t f s m next a b)
        (pair e.1 e.2))
  refine (direct.add both).weaken (fun _ _ _ h => h) ?_
  intro f _
  rw [activationExpand,mul_add]

theorem freshCover (each : t ≠ r.last → ∀ a, childCover t V (D a)
    (fun f => w * activationPart price r t f s m i (i+(mode == 2).toNat) a)) :
    childCover t V (fun x y tr => t ≠ r.last ∧ ∃ a, D a x y tr)
      (fun f => w * ((newActions r t s i mode).map
        (actionCost price r t f s m mode)).sum) := by
  by_cases last : t = r.last
  · exact childCover.empty (by simp [last]) (by simp [activationSum,last])
  refine (childCover.bits (fun a f => activationPart price r t f s m i
    (i+(mode == 2).toNat) a) (each last)).weaken (fun _ _ _ h => h.2) ?_
  intro f _
  simp only [activationSum,beq_iff_eq,if_neg last,le_refl]

#print axioms activationCover
#print axioms freshCover
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
