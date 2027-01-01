import HeavyHistoryMask2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

variable (v : Data) (k : Fin 3) (j : ℕ) (z : Fin 11) (l : Entry)
  (f a : Option (Fin 4)) (b : Read.Word)

def block : _root_.Uniform2752.Heavy.Middle.Contact.Block :=
  ⟨l.fromState.1.val,l.count.val,f.isSome,(inputs v k z).slots l.fromState.2,radix z.val⟩

theorem volume_eq :
    (block v k z l f).cost =
      (((inputs v k z).slots l.fromState.2 - l.fromState.1.val).descFactorial
        (l.count.val - compulsory f) : ℚ) /
      (denominator z (l.fromState.1.val+l.count.val) (l.count.val-compulsory f) : ℚ) := by
  have cf : f.isSome.toNat = compulsory f := by cases f <;> rfl
  unfold _root_.Uniform2752.Heavy.Middle.Contact.Block.cost
    _root_.Uniform2752.Heavy.Middle.Contact.Block.falling
    _root_.Uniform2752.Heavy.Middle.Contact.Block.extra
    _root_.Uniform2752.Heavy.Middle.Contact.Block.runs
  simp only [block,cf,denominator,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  rw [pow_succ,mul_pow]
  ring

abbrev Lane := Positions l.fromState.1.val l.count.val f
abbrev Sample := Fin (radix z.val) × (Lane l f → Draw (Fin (radix z.val)))

def valid := Words.legal (inputs v k z) l.fromState.1.val l.toState.1.val l.count.val f

def pool := feasible (R:=Fin (radix z.val))
  (starts (inputs v k z) l.fromState.1.val l.count.val f) b l.toState.1.val

def fee (x : Sample z l f) :=
  if valid v k z l f ∧ x.2 ∈ pool v k z l f b then
    toll v j z l a (common (strict z) x.1 b x.2) else 0

theorem fee_nn (x : Sample z l f) : 0 ≤ fee v k j z l f a b x := by
  unfold fee
  split
  · exact toll_nn ..
  exact le_rfl

#print axioms volume_eq
#print axioms fee_nn
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
