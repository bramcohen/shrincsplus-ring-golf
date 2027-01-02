import SignHeadValues

/-! Convert the three words in each fixed slot back to the exact
nonce, top quotient or carry. No field-size hypothesis is needed. -/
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

private theorem readPair (s : MachineState) (i : Nat)
    (pad : s.getMem (PackValue.addr i + 16) = 0) :
    (PackValue.triple s.mem i).toNat =
      value (s.getMem (PackValue.addr i)) (s.getMem (PackValue.addr i + 8)) := by
  let x := PackValue.addr i
  change (s.getMem (x+16) ++ (s.getMem (x+8) ++ s.getMem x)).toNat = _
  rw [show s.getMem (x+16) = 0 from pad, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (s.getMem (x+8) ++ s.getMem x).isLt,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (s.getMem x).isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,show (0 : Word).toNat = 0 from rfl,value]
  dsimp only [x]
  omega

private theorem join {x y : Word} {r : Nat} (l : x = low r) (h : y = high r)
    (small : r < 2^128) : value x y = r := by
  rw [l,h,value,low,high,HT3.word,HT3.word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

private theorem fits (x y : Word) : value x y < 2^128 := by
  unfold value
  have := x.isLt
  have := y.isLt
  omega

private theorem labelFits (pr : Prior p d s) (i : Fin 4) : labels pr i < 2^128 := by
  unfold labels
  split <;> exact fits _ _

/-- In particular the third salt word is zero, even before verifying
that the first field is in range. -/
theorem salt_value (w : HeadTrail pr) (z : Blank d)
    (hit : AttachedEntry entry q old d n b a p) :
    (PackValue.triple s.mem 0).toNat = (Loop.nonce (Loop.baseOf entry q) (2^25) n).val := by
  obtain ⟨lo,hi⟩ := w.salt.read hit
  rw [readPair s 0 (w.blank z 0x70010 (by decide))]
  have bound := ZMod.val_lt (Loop.nonce (Loop.baseOf entry q) (2^25) n)
  change value (s.getMem 0x70000) (s.getMem 0x70008) = _
  rw [lo,hi,value,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem nonce_value (w : HeadTrail pr) (z : Blank d) (i : Fin 4) :
    (PackValue.triple s.mem (134+i.val)).toNat = (nonces pr i).toNat := by
  have addr : ∀ j : Fin 4, PackValue.addr (134+j.val) + 16 ∈ pads ∧
      PackValue.addr (134+j.val) + 8 ∈ pads := by apply four <;> decide
  rw [readPair s _ (w.blank z _ (addr i).1), w.blank z _ (addr i).2, w.readNonce i, value]
  simp

theorem other_value (w : HeadTrail pr) (z : Blank d) :
    (PackValue.triple s.mem 139).toNat = other p d :=
  (readPair s 139 (w.blank z _ (by decide))).trans w.readOther

theorem carry_value (w : HeadTrail pr) (z : Blank d) (i : Fin 4) :
    (PackValue.triple s.mem (140+i.val)).toNat = labels pr i / divisor i := by
  have addr : ∀ j : Fin 4, PackValue.addr (140+j.val) + 16 ∈ pads := by apply four <;> decide
  rw [readPair s _ (w.blank z _ (addr i))]
  exact join (w.readCarry i).1 (w.readCarry i).2
    (lt_of_le_of_lt (Nat.div_le_self _ _) (labelFits pr i))

end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
