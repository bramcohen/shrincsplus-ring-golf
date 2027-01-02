import SignSaltPath
import SignMenuRouteThird

/-! Transport the decoded salt and prior records through the first
three owner menu visits, including either comparison outcome. -/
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
open Stores
variable {v w : MachineState}

/-- Common frame of the owner menus and the later offer scans. Include the
selector bytes, decoded row and profile, path cursor, packer inputs and
loaded tables. Exclude the HASH packet, caches and refusal counter. -/
def OwnerInputs (s t : MachineState) : Prop :=
  ∀ x : Word, x.toNat < 0x18f8 ∨ (0x1900 ≤ x.toNat ∧ x.toNat < 0x1928) ∨
    (0x70000 ≤ x.toNat ∧ x.toNat < 0x80000) ∨ 0xff6000 ≤ x.toNat →
    t.getMem x = s.getMem x

theorem OwnerInputs.trans (before : OwnerInputs s t) (after : OwnerInputs t u) :
    OwnerInputs s u := fun x hx => (after x hx).trans (before x hx)

theorem OwnerInputs.salt (keep : OwnerInputs s t) : SameSalt s t :=
  ⟨keep _ (by decide),keep _ (by decide)⟩

def OwnerInputs.records (keep : OwnerInputs s t) (f : SaltRecords p a old d s) :
    SaltRecords p a old d t := by
  refine ⟨f.toRecords.move (fun x lo hi => keep x (by omega)) ?_,f.salt.trans keep.salt⟩
  intro x hx
  apply keep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> decide

theorem OwnerInputs.menu {pc : Word} {frame slot len : Nat}
    (e : OwnerMenu.Entry s pc frame slot len) (out : OwnerMenu.Result q s u t pc frame slot len) :
    OwnerInputs s t := fun x hx => out.fixed e x (by omega)

theorem FirstTrace.owner_inputs (r : FirstTrace A old d p n b q s v t) : OwnerInputs v t := by
  obtain ⟨_,_,_,keep,visit,out⟩ := r.trace
  exact OwnerInputs.trans (fun x _ => congrFun keep.mem x) (.menu visit.entry out)

theorem Second.owner_inputs (r : Second A old d p n b q s v t) : OwnerInputs v t := by
  obtain ⟨_,_,_,first,_,visit,out,_⟩ := r.trace
  have before := first.owner_inputs.trans (fun x hx => visit.outside x (by omega))
  exact before.trans (.menu visit.entry out)

theorem Comparison.owner_inputs (c : Comparison A old d p n b q s v t) : OwnerInputs v t := by
  obtain ⟨_,second,_,cmp,_⟩ := c.trace
  exact second.owner_inputs.trans (fun x hx => cmp.outside x (by omega))

theorem FirstPair.owner_inputs (pair : FirstPair A old d p n b q s v t) : OwnerInputs v t := by
  rcases pair.outcome with ⟨c,_⟩|⟨_,_,c,_,_,_,joined⟩
  · exact c.owner_inputs
  · exact c.owner_inputs.trans (fun x hx => joined.keep x (by omega))

theorem AfterPair.owner_inputs (r : AfterPair A old d p n b q s v t) : OwnerInputs v t := by
  obtain ⟨_,pair,draw⟩ := r.previous
  exact pair.owner_inputs.trans (fun x hx => draw.outside x (by omega))

theorem Third.owner_inputs (r : Third A old d p n b q s v t) : OwnerInputs v t := by
  obtain ⟨_,_,_,_,_,_,_,_,prior,visit,_,_,_,out,_⟩ := r.trace
  have before := prior.owner_inputs.trans (fun x _ => congrFun visit.mem x)
  exact before.trans (.menu visit.entry out)

/-- The first two cold visits, the optional parent HASH and the
third visit use at most 148 blocks. Keep the salt on this same run. -/
theorem Search.third_salt (r : Search A old d p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) (f : SaltRecords p a old d v) :
    Piece image q (fun t =>
      Third A old d p n b q s v t ∧ Nonempty (SaltRecords p a old d t)) v 148 := by
  refine PaidSign.Piece.bind (c := 0) (r.third q support) ?_
  intro t out
  exact ⟨0,.next ⟨out,⟨out.owner_inputs.records f⟩⟩⟩

end Alias29.U2752.Signer.Scan.Attached.Route
