import Uniform2754HighSourceFirst
import Alias29ContactsDrawAll

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def swapFirst {A : Type} [DecidableEq A] (X : A → Type) (a : A) :
    X a × ((i : A) → X i) ≃ X a × ((i : A) → X i) where
  toFun x := (x.2 a,Function.update x.2 a x.1)
  invFun x := (x.2 a,Function.update x.2 a x.1)
  left_inv x := by simp
  right_inv x := by simp

theorem meanAxis {A : Type} [Fintype A] [DecidableEq A] (X : A → Type)
    [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)] (a : A) (f : X a → ℚ) :
    avg (fun x : (i : A) → X i => f (x a)) = avg f := by
  have e := avgCongr (swapFirst X a) (fun x => f (x.2 a))
  rw [avgProd,avgProd] at e
  simpa only [swapFirst,Equiv.coe_fn_symm_mk,Function.update_self,avgConst] using e

variable (k : Fin 3)
theorem ticketAxes (f : Fin (Event.width k) → Bool → ℕ → ℚ) :
    avg (fun y : Ticket => f (Event.owner k y) (Event.turn y 0) (Event.digits y 0)) =
    avg (fun u => avg (fun d => avg (fun i : Fin 255 => f u d (topValue i.val)))) := by
  letI : ∀ i : Fin 11, Nonempty (Fin (radix i.val)) :=
    fun i => ⟨⟨0,(Paths.limits i.val).1⟩⟩
  have : Nonempty (Column × Event.Other k) :=
    Nonempty.map (fun z => (draw k z).2.2) (inferInstance : Nonempty Ticket)
  let g := fun (p : Core k × Vector11 × Column × Event.Other k) =>
    f p.1.1 (p.1.2 0) (topValue (p.2.1 0).val)
  change avg (fun y : Ticket => g (draw k y)) = _
  rw [avgCongr (draw k),avgProd]
  simp only [Equiv.apply_symm_apply,g,avgProd (A:=Vector11) (B:=Column × Event.Other k),avgConst]
  rw [avgProd (A:=Fin (Event.width k)) (B:=Bits 44)]
  apply congrArg avg
  funext u
  rw [meanAxis (fun _ : Fin 44 => Bool) 0 (fun d => avg
    (fun v : Vector11 => f u d (topValue (v 0).val)))]
  apply congrArg avg
  funext d
  exact meanAxis (fun i : Fin 11 => Fin (radix i.val)) 0 (fun i => f u d (topValue i.val))

theorem digitLimit (x : Ticket) : Event.digits x 0 < 8 := by
  rw [Event.digits,ordinaryAt _ _ 0 rfl]
  exact Nat.lt_succ_of_le (Paths.bounded 0 _ _)

theorem lessTop : ∀ i : Fin 8, ∑ r : Fin 255, (if topValue r.val < i.val then (1:ℚ) else 0) =
    (priorCount topHist i.val:ℚ) := by decide +kernel

def slotCost (x : Ticket) (m : ℚ) (y : Ticket) :=
  if Event.owner k y = Event.owner k x then
    if Event.turn y 0 = Event.turn x 0 ∧ Event.digits y 0 < Event.digits x 0 then m else 0
  else 1

theorem centeredMean (x : Ticket) (m : ℚ) :
    avg (fun d : Bool => avg (fun i : Fin 255 =>
      if d=Event.turn x 0 ∧ topValue i.val < Event.digits x 0 then m else 0)) =
      (priorCount topHist (Event.digits x 0):ℚ) * m / 510 := by
  have h : ∑ i : Fin 255, (if topValue i.val < Event.digits x 0 then m else 0) =
      (priorCount topHist (Event.digits x 0):ℚ) * m := by
    rw [←lessTop ⟨_,digitLimit x⟩,sum_mul]
    apply sum_congr rfl
    intro i _
    simp [ite_mul]
  unfold avg
  rw [Fintype.sum_bool]
  cases e : Event.turn x 0 <;> simp [h] <;> ring

theorem oneSlot (x : Ticket) (m : ℚ) :
    avg (slotCost k x m) =
      ((Event.width k-1:ℕ)*510 + (priorCount topHist (Event.digits x 0):ℚ)*m) /
        ((Event.width k:ℚ)*510) := by
  unfold slotCost
  rw [ticketAxes k (fun u d z => if u=Event.owner k x then
    if d=Event.turn x 0 ∧ z<Event.digits x 0 then m else 0 else 1)]
  let p := Event.owner k x
  have each (u : Fin (Event.width k)) :
      avg (fun d : Bool => avg (fun i : Fin 255 => if u=p then
        if d=Event.turn x 0 ∧ topValue i.val < Event.digits x 0 then m else 0 else 1)) =
      1 + if u=p then (priorCount topHist (Event.digits x 0):ℚ)*m/510-1 else 0 := by
    by_cases h : u=p
    · simp only [if_pos h,centeredMean];ring
    simp only [if_neg h,avgConst,add_zero]
  dsimp only [p] at each
  simp only [each]
  simp only [avg,Fintype.card_fin,sum_add_distrib,sum_ite_eq',mem_univ,if_true,
    sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [Nat.cast_sub (Event.limits k).1]
  push_cast
  ring
#print axioms ticketAxes
#print axioms oneSlot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
