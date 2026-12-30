import Uniform2752InteriorHistoryTicket
import Uniform2752InteriorHistoryIntervals

/-! A fresh dummy bit allows a fixed history to use a uniform
45-turn tape and an independent complete terminal column. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
open Finset Contacts PhysicalRanks Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev Remainder (k : Fin 3) := Fin (Event.width k) × Column × Event.Other k

def lastBit : Bool × Bits 44 ≃ Bits 45 := Fin.snocEquiv (fun _ : Fin 45 => Bool)

def toggle (used : Bool) (p : Bool × Bool) := if used then p.swap else p

theorem toggle_twice (used : Bool) (p : Bool × Bool) : toggle used (toggle used p) = p := by
  cases used <;> rfl

def rearrange (k : Fin 3) (used : Bool) :
    NonVector k × Bool ≃ (Bool × Bits 44) × Remainder k where
  toFun p :=
    let t := toggle used (p.2,p.1.2.1.1)
    ((t.1,p.1.1.2),p.1.1.1,(t.2,p.1.2.1.2),p.1.2.2)
  invFun z :=
    let t := toggle used (z.1.1,z.2.2.1.1)
    (((z.2.1,z.1.2),(t.2,z.2.2.1.2),z.2.2.2),t.1)
  left_inv p := by cases used <;> rfl
  right_inv z := by cases used <;> rfl

def helperTape (k : Fin 3) (used : Bool) : NonVector k × Bool ≃ Bits 45 × Remainder k :=
  (rearrange k used).trans (Equiv.prodCongr lastBit (Equiv.refl _))

variable {k : Fin 3} {q : ℕ}

theorem tape_early (x : NonVector k) (d used : Bool) (i : Fin 44) :
    (helperTape k used (x,d)).1 i.castSucc = x.1.2 i := by
  change Fin.snoc (α := fun _ => Bool) x.1.2 (toggle used (d,x.2.1.1)).1 i.castSucc = _
  simp

theorem tape_last (x : NonVector k) (d used : Bool) :
    (helperTape k used (x,d)).1 (Fin.last 44) = if used then x.2.1.1 else d := by
  change Fin.snoc (α := fun _ => Bool) x.1.2 (toggle used (d,x.2.1.1)).1 (Fin.last 44) = _
  cases used <;> simp [toggle]

theorem column_first (x : NonVector k) (d used : Bool) :
    (helperTape k used (x,d)).2.2.1.1 = if used then d else x.2.1.1 := by
  cases used <;> rfl

abbrev GuardData (k : Fin 3) (q : ℕ) := (Fin q → Remainder k) × NonVector k

def augmented (k : Fin 3) (used : Fin q → Bool) :
    Outside k q × Bits q ≃ (Fin q → Bits 45) × GuardData k q where
  toFun p := (fun i => (helperTape k (used i) (p.1.1 i,p.2 i)).1,
    (fun i => (helperTape k (used i) (p.1.1 i,p.2 i)).2),p.1.2)
  invFun z := ((fun i => ((helperTape k (used i)).symm (z.1 i,z.2.1 i)).1,z.2.2),
    fun i => ((helperTape k (used i)).symm (z.1 i,z.2.1 i)).2)
  left_inv p := by simp
  right_inv z := by simp

theorem tape_bound (used : Fin q → Bool) (g : Outside k q → ℚ)
    (A : (Fin q → Bits 45) → ℚ) (C : GuardData k q → ℚ)
    (cover : ∀ o d, g o ≤ A (augmented k used (o,d)).1 * C (augmented k used (o,d)).2) :
    avg g ≤ avg A * avg C := by
  rw [← avg_fst (Y := Bits q) g]
  refine (avg_mono (fun p : Outside k q × Bits q => cover p.1 p.2)).trans_eq ?_
  refine (avg_transport (augmented k used) (fun z => A z.1 * C z.2)).trans ?_
  rw [avg_prod]
  have inner (b : Fin q → Bits 45) : avg (fun r => A b * C r) = A b * avg C := by
    unfold avg
    rw [← mul_sum,mul_div_assoc]
  simp_rw [inner]
  exact avg_times A _

#print axioms toggle_twice
#print axioms tape_early
#print axioms tape_last
#print axioms column_first
#print axioms tape_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
