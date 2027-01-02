import SignLogA5Search2752
import SignLogA5History2752
import SignLogA5OwnerCuts2752
import SignLogOwnerSearchPair2752
import SignHeadExact

/-! See SignLogA5Front2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap (HasCounts)
open Attached (lower markValue)
open Attached.Route (Ring height HeadTrail)
open Issue (Prefix ownerStop)
open Uniform2752.GiveUp.Phys (selectPhys_some)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
attribute [local irreducible] RingRows.price
noncomputable section

variable {x : Paid} {d w u : MachineState} {y : ℕ}

private theorem goodJump (s : MachineState) (h : Hash) (p : Uniform2752.Digest.Place)
    (pc : s.pc = 0x20ac) : good h ownerStop (.leaf p) s (s.setPC 0x69cc) 1 := by
  have code : CodeAt image 0x20ac [0x1210406f] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have op : fetch image s = some (.base (.JAL .x0 0x4920)) :=
    (CodeAt.fetch code s pc).trans rfl
  apply goodOrdinary (by unfold ownerStop; rw [pc]; decide) op
  change some (s.setPC (s.pc + signExtend21 0x4920)) = _
  rw [pc]
  rfl

def model (x : Paid) (y : ℕ) := ownerStart x.v x.r x.a x.p y

structure Front (x : Paid) (d w : MachineState) (y : ℕ) (u s a b : MachineState) : Prop where
  pre : Prefix image x.h ownerStop u s 359
  frame : LowerFrame u s
  table : HasCounts s
  ring : Ring retryExtra x.old d x.p x.n x.k s
  target : readTarget s = y
  topBank : BankFrom x.old s
  choices : nextBank .ht0 s
  stored : PathWire.Stored (PathWire.profile x.p) s
  trail : ∃ pr : PathWire.Prior x.p d s, pr.call2 = w ∧ pr.ring = s ∧
    HeadTrail pr ∧ HeadTrail.Inputs pr ∧
    ∀ l, ∀ j, j < Attached.count l →
      (OwnerCodec.bytes (markValue l (pr.first (lower l)) j)).toNat < 2^121 * 131
  salt : SaltWords x.r s
  jump : good x.h ownerStop (.leaf x.p) (model x y) ((model x y).setPC 0x69cc) 1
  pair : ComparedSearch x.h x.p x.a x.r s ((model x y).setPC 0x69cc) a b
  lower : LowerFrame s a
  kept : Alias29.U2752.Retained.Kept s a
  throughRing : highFrame s a
  bankAtSeek : TopBank a
  isolated : highFrame x.v b
  fresh : FreshCounters a ∧ FreshCounters b
  headers : Stores.Owner.LogRows.JoinHeaders.Installed (height x.p) a ∧
    Stores.Owner.LogRows.JoinHeaders.Installed (height x.p) b
  ringFields : ∀ k, RingFields k a
  choicesAtSeek : nextBank .ht0 a
  permittedRun : ∃ j, good x.h ownerStop (.leaf x.p) ((model x y).setPC 0x69cc) b j ∧
    j ≤ 33688579
  initial : InitialPair (height x.p) a b
  counts : countFrame s a
  fixedTape : ∃ i,
    GoodBlocks x.h ownerStop (.leaf x.p) s a i (RingRows.price (height x.p).value.toNat 44) ∧
    i ≤ 33688579
  left : ∃ i, Prefix image x.h ownerStop s a i ∧ i ≤ 33688579
  right : ∃ j, Prefix image x.h ownerStop ((model x y).setPC 0x69cc) b j ∧ j ≤ 33688579

theorem Front.actualTrace {s a b : MachineState} (front : Front x d w y u s a b) :
    ∃ i, good x.h ownerStop (.leaf x.p) s a i ∧ i ≤ 33688579 := by
  obtain ⟨i,path,le⟩ := front.fixedTape
  exact ⟨i,path.good,le⟩

theorem firstSeeks (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) :
    ∃ s a b, Front x d w y u s a b := by
  obtain ⟨s,pre,fr,ring,target,tab,top,bank,stored,pr,call,endAt,trail,inputs,marks⟩ :=
    history x d w launch y u ready
  have salt : SaltWords x.r s := by
    have fuel : Uniform2752.GiveUp.Phys.LogCapPrefix.remFuel x.i = x.n := by
      unfold Uniform2752.GiveUp.Phys.LogCapPrefix.remFuel Paid.n
      omega
    unfold Paid.r LogCap.saltAt
    rw [fuel]
    obtain ⟨lo,hi⟩ := trail.salt.read launch.hit
    exact ⟨lo,hi,trail.blank launch.blank 0x70010 (by decide)⟩
  have first := paidTraced x.front x.scan x.paying launch.decode ring
    (selectPhys_some x.selected).1 x.r salt
  dsimp only at first
  rw [target] at first
  obtain ⟨_,a,b,traced⟩ := first
  have run := traced.pair
  have lo : 4 ≤ (height x.p).value.toNat := by cases height x.p <;> decide
  have hi : (height x.p).value.toNat ≤ 6 := by cases height x.p <;> decide
  have cost := RingRows.LogCharge.price_bound lo hi
  obtain ⟨i,left,il⟩ := run.left.prefixRun
  obtain ⟨j,right,jl⟩ := run.right.prefixRun
  refine ⟨s,a,b,pre,fr,tab,ring,target,top,bank,stored,⟨pr,call,endAt,trail,inputs,marks⟩,
    salt,goodJump _ _ _ rfl,run,traced.frame,
    .of_frame (fun q hq => traced.high q ((by decide : 0x800000 ≤ 0x830000).trans hq.1)),
    traced.high,traced.high.top top.small,
    ?_,traced.fresh,traced.headers,traced.fields,traced.high.next bank,traced.trace,run.initial,?_,traced.actualBlocks,⟨i,left,by omega⟩,j,right,by omega⟩
  · intro q hq
    have lo : 0x70678 ≤ q.toNat := by omega
    refine (traced.modelHigh q hq).trans ?_
    change (ownerStart x.v x.r x.a x.p y).getMem q = x.v.getMem q
    rw [ownerStart,install_above _ _ _ _ q lo,decode_above x.v x.r x.a x.p q lo]
  · intro q hq
    have := hq.bounds
    exact run.first.storage q (.inl (.inl (.inl (by omega))))

#print axioms firstSeeks
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
