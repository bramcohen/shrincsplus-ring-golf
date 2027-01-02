import SignHeadLimits

/-! Account for the fixed nonce and quotient rows when proving the
source conditions of the final callback. -/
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

open OwnerFinish (bank capacity SourceBounds)
open OwnerCodec (tip)
open Reveal.Opening (Row half quarter record)
open Reveal (lowerValue)

/-- The initial guard, unreplaced ring rows and upper leaf reveals. -/
def Earlier (k : Fin 4) (s : MachineState) :=
  ∀ i, (i = 1 ∨ (4 ≤ i ∧ i < 48) ∨ (69 ≤ i ∧ i < 134)) →
    (PackValue.triple s.mem i).toNat < capacity k i

/-- The remaining data specific to the opening and the chosen HT0
leaf. No condition is imposed on the old contents of replaced slots. -/
structure Opening (u : MachineState) : Prop where
  halfMark : (OwnerCodec.bytes (record u (Row.half.sibling u (u.getReg .x17)))).toNat < 2^121 * 131
  quarterMark : (OwnerCodec.bytes (record u (Row.quarter.sibling u (half u)))).toNat < 2^121 * 131
  nonce : (u.getWord32 (quarter u + 48)).toNat < 5
  choices : ∀ j d, (OwnerCodec.bytes (lowerValue u (bank j d))).toNat < 2^121 * 131

theorem sources (w : HeadTrail pr) (data : Inputs pr)
    (hit : AttachedEntry entry q old d n b a p)
    {r : Nat} {ps : Lower.Pairs} {k : Fin 4}
    (earlier : Earlier k s) (opening : Opening (tip r ps s)) :
    SourceBounds k (tip r ps s) := by
  have z := w.blank data.pads
  refine ⟨?_,opening.halfMark,opening.quarterMark,opening.nonce,
    z 0x70cf8 (by decide),z 0x70d00 (by decide),opening.choices⟩
  intro i hi a b c e
  by_cases here : i = 0 ∨ 134 ≤ i
  · exact w.fits data hit k i here hi c
  exact earlier i (by omega)

end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
