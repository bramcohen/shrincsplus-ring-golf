import SignLogA5Front2752
import SignHeadSources

/-! The two mark sources of SignLogA5OwnerBanks2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open OwnerCodec (tip bytes)
open OwnerFinish (bank)
open Reveal (lowerValue)
set_option autoImplicit false
set_option maxRecDepth 20000

variable {s t : MachineState} {x : Paid} {d w u a b : MachineState} {y : ℕ}

def emptyChoices (s : MachineState) : Prop :=
  ∀ q : Word, 0x800000 ≤ q.toNat → q.toNat < 0x800000 + 24*1134 → s.getMem q = 0

theorem emptyChoices.bound (z : emptyChoices s) : nextBank .ht0 s := by
  intro i hi j hj
  change i < 21 at hi
  change j < 54 at hj
  let p := Reveal.atN (0x800000 + 24*(54*i+j))
  have range : p.toNat = 0x800000 + 24*(54*i+j) := Reveal.atN_nat (by omega)
  have eight : (p+8).toNat = p.toNat + 8 := by
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
  have last : (p+16).toNat = p.toNat + 16 := by
    rw [BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl,Nat.mod_eq_of_lt (by omega)]
  change (OwnerCodec.bytes (lowerValue s p)).toNat < _
  rw [lowerValue,z p (by omega) (by omega),z (p+8) (by omega) (by omega),
    z (p+16) (by omega) (by omega)]
  decide

theorem tipChoices (q : nextBank .ht0 s) (r : ℕ) (ps : Lower.Pairs)
    (i : Fin 21) (j : Fin 54) :
    (OwnerCodec.bytes (lowerValue (tip r ps s) (bank i j))).toNat < 2^121 * 131 :=
  q i.val i.isLt j.val j.isLt

theorem Front.choicePair (f : Front x d w y u s a b) (init : nextBank .ht0 x.v)
    (left : highFrame a t) {v : MachineState} (right : highFrame b v) :
    nextBank .ht0 t ∧ nextBank .ht0 v :=
  ⟨left.next f.choicesAtSeek,right.next (f.isolated.next init)⟩

#print axioms emptyChoices.bound
#print axioms tipChoices
#print axioms Front.choicePair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
