import SignHeadCells
import SignPackValue

/-! Read the four nonces and first sibling quotients at the start
of owner search, directly from the pairs selected by the handoffs. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
open HT3 (low high value)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {old d s entry : MachineState} {p : Place} {pr : Prior p d s}
  {a : BitVec 256} {n b : Nat} {q : Hash}

private def leafNonce (pr : Prior p d s) (l : Layer) : Word :=
  Lower.nonce (pr.first (lower l))
    (Lower.chosen (lower l) (row p l) 0 (pr.pairs (lower l)))

private def firstLabel (pr : Prior p d s) (l : Layer) :=
  Lower.label (lower l) (row p l) (pr.pairs (lower l)) (pr.first (lower l))

/-- Ascending wire order, the reverse of the execution order. -/
def nonces (pr : Prior p d s) (i : Fin 4) : Word :=
  match i.val with
  | 0 => leafNonce pr .ht0
  | 1 => leafNonce pr .ht1
  | 2 => leafNonce pr .ht2
  | _ => HT3.nonceValue d p.2.2.2.val

def labels (pr : Prior p d s) (i : Fin 4) : Nat :=
  match i.val with
  | 0 => firstLabel pr .ht0
  | 1 => firstLabel pr .ht1
  | 2 => firstLabel pr .ht2
  | _ => HT3.label d p.2.2.2.val

def divisor (i : Fin 4) : Nat := [54398,55563,55713,55304].getD i.val 0

def other (p : Place) (d : MachineState) : Nat :=
  let off := HT3.opposite p.2.2.2.val (HT3.top p.2.2.2.val)
  value (d.getMem (5008+off)) (d.getMem (5016+off))

theorem four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by
  rintro ⟨i,h⟩
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | _+4 => omega

theorem readNonce (w : HeadTrail pr) :
    ∀ i : Fin 4, s.getMem (PackValue.addr (134+i.val)) = nonces pr i := by
  apply four
  · exact (w.after0 (by decide)).trans w.zero.after.nonce
  · exact (w.after1 (by decide) (by decide)).trans w.one.after.nonce
  · exact (w.after2 (by decide) (by decide) (by decide)).trans w.two.after.nonce
  · exact (w.after3 (by decide) (by decide) (by decide) (by decide)).trans pr.top.leafNonce

theorem readCarry (w : HeadTrail pr) :
    ∀ i : Fin 4, let m := PackValue.addr (140+i.val)
      let u := labels pr i / divisor i
      s.getMem m = low u ∧ s.getMem (m+8) = high u := by
  apply four
  · exact ⟨(w.after0 (by decide)).trans w.zero.after.lo,
           (w.after0 (by decide)).trans w.zero.after.hi⟩
  · exact ⟨(w.after1 (by decide) (by decide)).trans w.one.after.lo,
           (w.after1 (by decide) (by decide)).trans w.one.after.hi⟩
  · exact ⟨(w.after2 (by decide) (by decide) (by decide)).trans w.two.after.lo,
           (w.after2 (by decide) (by decide) (by decide)).trans w.two.after.hi⟩
  · exact ⟨(w.after3 (by decide) (by decide) (by decide) (by decide)).trans pr.top.lo,
           (w.after3 (by decide) (by decide) (by decide) (by decide)).trans pr.top.hi⟩

theorem readOther (w : HeadTrail pr) :
    value (s.getMem (PackValue.addr 139)) (s.getMem (PackValue.addr 139 + 8)) = other p d :=
  congrArg₂ value
    ((w.after3 (by decide) (by decide) (by decide) (by decide)).trans pr.top.oppositeLo)
    ((w.after3 (by decide) (by decide) (by decide) (by decide)).trans pr.top.oppositeHi)

end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
