import SignLeafCombined
import SignHeadTargets
import SignHeadLimits

/-! Statement and proofs; built by the lead before landing.

The saved target word at the handoff of a layer is the exact remainder of the signer label by the
divisor, since the divisor fits a machine word. With the draw carry equal to that word, the
decoded screened draw passes the verifier's leaf guard: the combined value is the label, which is
below the layer radix because the retained label width is 64 plus the layer shift. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
open Lower (Pairs)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {d s t : MachineState} {p : Place} {pr : Prior p d s} {r : Nat} {ps : Pairs}
  {ans : BitVec 256} {k : Fin 4}

theorem width_shift (i : Fin 4) : width i = 64 + Verifier.LayerCheck.shift i :=
  four (P := fun j : Fin 4 => width j = 64 + Verifier.LayerCheck.shift j)
    (by decide) (by decide) (by decide) (by decide) i

theorem divisor_word (i : Fin 4) : 0 < divisor i ∧ divisor i < 2^64 :=
  four (P := fun j : Fin 4 => 0 < divisor j ∧ divisor j < 2^64)
    (by decide) (by decide) (by decide) (by decide) i

theorem label_radix (input : Inputs pr) (i : Fin 4) :
    labels pr i < Verifier.LayerCheck.radix i := by
  unfold Verifier.LayerCheck.radix
  rw [← width_shift]
  exact input.first i

theorem target_toNat (w : HeadTrail pr) (i : Fin 4) :
    ((targetState pr i).getMem 0x18f0).toNat = labels pr i % divisor i := by
  rw [target_value w i]
  unfold HT3.word
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (divisor_word i).1).trans (divisor_word i).2)

theorem pass_of_target (keep : Stores.OwnerOffer.Batch.Retains s t) (w : HeadTrail pr)
    (z : Blank d) (h : OwnerFinish.Ranges (OwnerFinish.input r ps t ans))
    (ys : OwnerCodec.Path k) (input : Inputs pr) (l : Fin 4) (x : BitVec 144)
    (v : Uniform2752.CountScreen.Draw.Entry l.val)
    (dec : Uniform2752.CountScreen.Draw.decode l.val x = some v)
    (hv : v.carry = ((targetState pr l).getMem 0x18f0).toNat)
    (cover : (Uniform2752.CountScreen.layer l.val).Covers v.word) :
    Verifier.FirstPlain.Pass (h.head.attach ys) l x v :=
  ⟨dec,
    combined_small keep w z h ys l v (hv.trans (target_toNat w l)) (label_radix input l),
    cover⟩

#print axioms width_shift
#print axioms divisor_word
#print axioms label_radix
#print axioms target_toNat
#print axioms pass_of_target
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
