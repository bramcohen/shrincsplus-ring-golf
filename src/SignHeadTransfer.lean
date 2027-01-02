import SignHeadSources
import SignSaltMenus

/-! Move the fixed fields through the owner menus and any following
interval that preserves the owner's input words. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open PathWire (Span Prior SamePads profile owner ownerStart ownerRow)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old d s t u entry : MachineState} {p : Place}
  {n b rest : Nat} {q : Hash} {a : BitVec 256} {mark : Mark} {l : Layer}
  {P : Projection} {st : St} {budget : Layer → Nat} {post : MachineState → Prop}

open HeadTrail (Earlier Opening)

theorem OwnerInputs.head (keep : OwnerInputs s t) : HeadFrame s t := by
  intro x hx
  unfold HeadWord at hx
  exact keep x (by omega)

theorem OwnerInputs.trail (keep : OwnerInputs s t) {f : SaltRecords p a old d s}
    (seen : HeadTrail f.prior) : HeadTrail (keep.records f).prior :=
  seen.move (fun x lo hi => keep x (by omega)) keep.head

theorem OwnerInputs.bounds (keep : OwnerInputs s t) {f : SaltRecords p a old d s}
    (data : HeadTrail.Inputs f.prior) : HeadTrail.Inputs (keep.records f).prior :=
  ⟨data.pads,data.top,data.nonce,data.first⟩

theorem OwnerInputs.triple (keep : OwnerInputs s t) (i : Nat) (hi : i < 180) :
    PackValue.triple t.mem i = PackValue.triple s.mem i := by
  have base : (PackValue.addr i).toNat = 0x70000 + 24*i := by
    rw [PackValue.addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have equal (k : Word) (hk : k.toNat ≤ 16) :
      t.getMem (PackValue.addr i+k) = s.getMem (PackValue.addr i+k) := by
    apply keep
    rw [BitVec.toNat_add,base,Nat.mod_eq_of_lt (by omega)]
    omega
  have low : t.getMem (PackValue.addr i) = s.getMem (PackValue.addr i) := keep _ (by omega)
  unfold MachineState.getMem at low equal
  rw [PackValue.triple,PackValue.triple,low,equal 8 (by decide),equal 16 (by decide)]

theorem OwnerInputs.earlier {k : Fin 4} (keep : OwnerInputs s t)
    (before : Earlier k s) : Earlier k t := by
  intro i hi
  rw [keep.triple i (by omega)]
  exact before i hi

/-- All but the opening data may be supplied at the original owner
seek. The pair and its menu links do not have to exist yet there. -/
theorem OwnerInputs.sources {f : SaltRecords p a old d s}
    (keep : OwnerInputs s t) (seen : HeadTrail f.prior) (data : HeadTrail.Inputs f.prior)
    (hit : AttachedEntry entry q old d n b a p)
    {r : Nat} {ps : Lower.Pairs} {k : Fin 4}
    (earlier : Earlier k s) (opening : Opening (OwnerCodec.tip r ps t)) :
    OwnerFinish.SourceBounds k (OwnerCodec.tip r ps t) :=
  (keep.trail (f := f) seen).sources (keep.bounds (f := f) data) hit
    (keep.earlier earlier) opening

end Alias29.U2752.Signer.Scan.Attached.Route
