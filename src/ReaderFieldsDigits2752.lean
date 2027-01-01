import SignRouteOfferFrame
import ReaderFieldsSaved2752

/-! Read exactly the selected incoming bank locations. See R9aFields2752. -/
namespace Alias29.U2752.Signer.Scan.Attached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen (layer)
open Route.LowerCall (parent)
open Stores.UpperOffer.Callback (Back Completed)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layer} {s t u v : MachineState} {a : BitVec 256}

theorem same_digit (left : Completed (parent l) s t a) (lh : Back (parent l) t 1)
    (right : Completed (parent l) u v a) (rh : Back (parent l) v 1)
    (i : ℕ) (hi : i < count l) : Reveal.digit t i = Reveal.digit v i := by
  have len : (layer (parent l).idx).plain + 9 = count l := by cases l <;> decide
  let j : Fin ((layer (parent l).idx).plain + 9) := ⟨i,by omega⟩
  have lt := left.output (left.selected_iff.mp lh).1 j
  have rt := right.output (right.selected_iff.mp rh).1 j
  apply BitVec.eq_of_toNat_eq
  unfold Reveal.digit Reveal.atN
  rw [Nat.mul_comm 8]
  exact lt.trans rt.symm

def threeWords (t v : MachineState) (p : Word) :=
  t.getMem p = v.getMem p ∧ t.getMem (p+8) = v.getMem (p+8) ∧
    t.getMem (p+16) = v.getMem (p+16)

def selectedWords (l : Layer) (t v : MachineState) (i : ℕ) : Prop :=
  match l with
  | .ht0 => threeWords t v (Reveal.Lower.source .one t i)
  | .ht1 => threeWords t v (Reveal.Lower.source .two t i)
  | .ht2 =>
    let k := Reveal.Top.mark (t.getMem 0x1100).toNat i t
    t.getMem 0x1100 = v.getMem 0x1100 ∧
    t.getMem (Reveal.Top.low k) = v.getMem (Reveal.Top.low k) ∧
    t.getMem (Reveal.Top.low k+8) = v.getMem (Reveal.Top.low k+8) ∧
    t.getWord32 (Reveal.Top.high k) = v.getWord32 (Reveal.Top.high k)

theorem selected_record (left : Completed (parent l) s t a) (lh : Back (parent l) t 1)
    (right : Completed (parent l) u v a) (rh : Back (parent l) v 1)
    (i : ℕ) (hi : i < count l) (cells : selectedWords l t v i) :
    markValue l t i = markValue l v i := by
  have dig := same_digit left lh right rh i hi
  have small (r : Reveal.Lower) (eq : threeWords t v (r.source t i)) :
      Reveal.lowerValue t (r.source t i) = Reveal.lowerValue v (r.source v i) := by
    have addr : r.source v i = r.source t i := by unfold Reveal.Lower.source; rw [dig]
    rw [addr]
    unfold Reveal.lowerValue
    rw [eq.1,eq.2.1,eq.2.2]
  cases l with
  | ht0 => exact small .one cells
  | ht1 => exact small .two cells
  | ht2 =>
    simp only [selectedWords] at cells
    have addr : Reveal.Top.mark (v.getMem 0x1100).toNat i v =
        Reveal.Top.mark (t.getMem 0x1100).toNat i t := by
      rw [Reveal.Top.mark,Reveal.Top.mark,dig,cells.1]
    simp only [markValue,Reveal.Top.value,addr,cells.2.1,cells.2.2.1,cells.2.2.2]

#print axioms same_digit
#print axioms selected_record
end Alias29.U2752.Signer.Scan.Attached
