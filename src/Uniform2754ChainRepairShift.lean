import Uniform2754ChainRepairBills
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {F G : ℕ → ℚ}

theorem evolveZero (s : ℕ) (x : List Wide.Ticket) :
    evolve s x (fun _ => 0)=0 := by
  induction x with
  | nil => rfl
  | cons t x ih => simp [evolve,ih]

theorem evolvePlus (s : ℕ) (x : List Wide.Ticket) (F G : ℕ → ℚ) :
    evolve s x (fun k => F k+G k)=evolve s x F+evolve s x G := by
  induction x generalizing F G with
  | nil => rfl
  | cons t x ih =>
    rw [evolve,evolve,evolve,←ih]
    apply congrArg (evolve s x)
    funext j
    ring

theorem evolveScale (s : ℕ) (x : List Wide.Ticket) (v : ℚ) (F : ℕ → ℚ) :
    evolve s x (fun k => v*F k)=v*evolve s x F := by
  induction x generalizing F with
  | nil => rfl
  | cons t x ih =>
    rw [evolve,evolve,←ih]
    apply congrArg (evolve s x)
    funext j
    ring

theorem evolvePos (s : ℕ) (x : List Wide.Ticket) (p : ∀ i,0≤F i) :
    0≤evolve s x F := by
  induction x generalizing F with
  | nil => exact p _
  | cons t x ih =>
    rw [evolve]
    apply ih
    exact fun i => add_nonneg (mul_nonneg (Credit.pinLow zero_le_one _ _ _) (p _))
      (mul_nonneg (Credit.pinLow zero_le_one _ _ _) (p _))

theorem evolveSum {I : Type} [DecidableEq I] (s : ℕ) (x : List Wide.Ticket) (D : Finset I) (f : I → ℕ → ℚ) :
    evolve s x (fun j => ∑ i∈D,f i j) = ∑ i∈D,evolve s x (f i) := by
  induction D using Finset.induction_on with
  | empty => simp [evolveZero]
  | insert i D m ih => simp only [sum_insert m,evolvePlus,ih]

theorem evolveAppend (s : ℕ) (x y : List Wide.Ticket) (f : ℕ → ℚ) :
    evolve s (x++y) f = evolve s x (fun i => evolve s y (fun j => f (i+j))) := by
  induction x generalizing f with
  | nil => simp [evolve]
  | cons t x ih =>
    rw [List.cons_append,evolve,ih,evolve]
    apply congrArg (evolve s x)
    funext i
    rw [evolvePlus,evolveScale,evolveScale]
    simp only [Nat.add_right_comm i 1]
#print axioms evolveAppend
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

