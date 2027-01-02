import VerifierRingWalkLoop
import VerifierLoadedGuard2752

/-! From the loaded guard result to the ordered labels at PC 7260.
This calculation uses the first 46 decoded marks. The remaining
fixed fields and all path records are carried to the owner entry. -/
namespace Alias29.U2752.Verifier.RingWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open Forward (value rowCap slot)
open Unary (Node)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
attribute [local irreducible] Forward.item Forward.serial

attribute [local irreducible] Unpack.guardResult descend
open Unpack (AtSibling)

variable {z s t : MachineState} {input : ShrincsGolf.Input size .verify} {a : Accepted}
  {w : Wire.Sig2752 (Descriptors.profileIndex a)} {h : Hash}

def fields (a : Accepted) (w : Wire.Sig2752 (Descriptors.profileIndex a)) : Inputs :=
  ⟨Unpack.tag a, BitVec.ofNat 64 w.ringNonce.val <<< (32 : Nat),
    fun i => if hi : i < 131 then Unpack.node (w.marks ⟨i,hi⟩).val else Unpack.node 0⟩

def labels (a : Accepted) (w : Wire.Sig2752 (Descriptors.profileIndex a)) (h : Hash) :=
  descend h a (fields a w) 45 (Unpack.guardResult a w.guard.val h)

private theorem mark (p : AtSibling z s input a w h) (i : Nat) (hi : i < 46) :
    label (RingSibling.mark s i) = (fields a w).mark i := by
  have small : i < 131 := by omega
  have r : Combine.record s (Combine.slot 0x2000 (i+1)) = (w.marks ⟨i,small⟩).val := by
    rw [show Combine.slot 0x2000 (i+1) = Combine.slot 0x2020 i by
      unfold Combine.slot
      rw [show 0x2000 + 32*(i+1) = 0x2020 + 32*i by omega]]
    exact (p.records.fixed.marks ⟨i,small⟩).field
  rw [RingSibling.mark_of_record r,fields]
  simp only [dif_pos small]
  rfl

theorem ready (p : AtSibling z s input a w h) :
    Ready a (fields a w) s 45 (Unpack.guardResult a w.guard.val h) := by
  obtain ⟨y,_,lim⟩ := p.limit
  exact ⟨⟨⟨y,lim⟩,p.ports.head,p.nonce,p.rows,mark p⟩,p.pc,⟨p.pointer,p.row,p.sibling⟩,
    ⟨p.normal,p.ports.mode,p.ports.input,p.ports.len,p.ports.output,p.ports.pad⟩,
    owner_eq p.result⟩

/-- State before the owner-root prefix reads the position and owner
index. The two child labels are functions of the parsed data alone
once the HASH answer function is fixed. -/
structure AtOwner (z t : MachineState) (input : ShrincsGolf.Input size .verify)
    (a : Accepted) (w : Wire.Sig2752 (Descriptors.profileIndex a)) (h : Hash) : Prop where
  pc : t.pc = 7260
  next : RingSibling.Next t 0
  ports : RingSibling.Ports t
  pair : children t = labels a w h
  stored : Known a (fields a w) t
  records : Unpack.Records t w
  inputs : readInputs .verify t = input
  bank : RankFront.Loaded t
  data : ∀ q : Word, base ≤ q.toNat → t.getMem q = z.getMem q
  metadata : ∃ u v, RingDigits.AtUnpack u v a ∧
    ∀ q : Word, 4192 ≤ q.toNat → q.toNat < 5184 → t.getMem q = v.getMem q

theorem to_owner (p : AtSibling z s input a w h) :
    ∃ t, AtOwner z t input a w h ∧ Run h s t (instructions a 45) (blocks a 45) ∧ Keep s t := by
  have start := ready p
  obtain ⟨t,run,k,next,ports,order⟩ := walk start (by decide) h
  have same (q : Word) (hi : 4192 ≤ q.toNat) : t.getMem q = s.getMem q :=
    k.mem q (.inr (.inr (.inr hi)))
  refine ⟨t,⟨next.pc,next,ports,order,start.toKnown.keep k,
    p.records.keep (fun q lo _ => same q (by omega)),
    VerifyDigest.retain p.inputs (fun q _ hi => k.mem q (.inl (by omega))),
    p.bank.keep ?_,?_,?_⟩,run,k⟩
  · intro q lo _
    exact same q (by unfold RankFront.start at lo; omega)
  · intro q lo
    exact (same q (by unfold base at lo; omega)).trans (p.data q lo)
  · obtain ⟨u,v,post,keep⟩ := p.metadata
    exact ⟨u,v,post,fun q lo hi => (same q lo).trans (keep q lo hi)⟩

end Alias29.U2752.Verifier.RingWalk
