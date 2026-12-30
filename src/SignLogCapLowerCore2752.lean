import SignLogCapLowerFrameResume2752
import SignLogCapLowerFrameSave2752
import SignLogCapLowerOtherRows2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (leaf_index)
open LogHeads.Append (pointer)
open LowerFrames (base addr_nat count_le w)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr incWord)
open WordMem
variable {l : Layer} {a b : Account} {s t : MachineState} {i j step r v : Nat} {x : Word}

open Signer.Scan.Attached.Route.LowerCall (Again)
open Signer.Scan.Stores.UpperOffer (Snapshot)
variable {h : Hash}

structure Settings (s : MachineState) : Prop where
  ports : TopHash.Ports s
  ctrl : s.getReg .x3 = 0xb2000
  root : s.getReg .x6 = addr 1
  mode : s.getReg .x7 = 0

structure Core (l : Layer) (a : Account) (s : MachineState) : Prop extends Settings s where
  frames : Frames l a s
  arena : Arena l a s

theorem Settings.move (c : Settings s) {rs : List Reg} (reg : RegsPreserved rs s t)
    (free : ∀ r ∈ [Reg.x5,.x10,.x11,.x12,.x27,.x3,.x6,.x7], r ∉ rs) : Settings t :=
  ⟨⟨(reg _ (free _ (by decide))).trans c.ports.mode,
    (reg _ (free _ (by decide))).trans c.ports.src,
    (reg _ (free _ (by decide))).trans c.ports.bytes,
    (reg _ (free _ (by decide))).trans c.ports.dst,
    (reg _ (free _ (by decide))).trans c.ports.radix⟩,
    (reg _ (free _ (by decide))).trans c.ctrl,
    (reg _ (free _ (by decide))).trans c.root,
    (reg _ (free _ (by decide))).trans c.mode⟩

theorem Core.kept (c : Core l a s) (keep : TopSeek.Kept s t) : Core l a t :=
  ⟨c.toSettings.move keep.regs (by intro z; cases z <;> decide),
    c.frames.move rfl (fun _ _ _ _ _ => congrFun keep.mem _),
    c.arena.above (fun _ _ => congrFun keep.mem _) c.arena.valid rfl⟩

theorem Core.changed (c : Core l a s) (hi : i < count l)
    (ptr : s.getReg .x4 = addr i) (chg : Changed s t x)
    (valid : Account.Valid l (a.scan i v)) : Core l (a.scan i v) t := by
  have low : (stateAddr s).toNat < 0xc0000 := by
    have h := hi.trans_le (count_le l)
    rw [stateAddr,ptr,offset_num hi (by decide : (24 : Word).toNat < 64),
      base,show (24 : Word).toNat = 24 from rfl]
    omega
  exact ⟨c.toSettings.move chg.regs (by intro z; cases z <;> decide),
    c.frames.changed rfl hi ptr chg,c.arena.changed chg low valid rfl⟩

theorem Core.saved (c : Core l a s) (lo : 2 ≤ i) (hi : i < count l)
    (ptr : s.getReg .x4 = addr i) (free : a.len i < capacity l i)
    (out : Returned l s t) (arena : Arena l (a.bump i) t) : Core l (a.bump i) t :=
  ⟨c.toSettings.move out.regs (by intro z; cases z <;> decide),
    c.frames.returned out ptr lo hi free,arena⟩

theorem Core.resume (c : Core l a s) (go : Again h l s t) : Core l a t :=
  ⟨⟨⟨go.next.hash,go.next.src,go.next.len,go.next.dst,
    (congrArg Snapshot.radix go.done.snapshot).trans c.ports.radix⟩,
    go.next.ctrl,(congrArg Snapshot.root go.done.snapshot).trans c.root,
    (congrArg Snapshot.pass go.done.snapshot).trans c.mode⟩,
    c.frames.resume go,c.arena.resume go⟩

#print axioms Core.kept
#print axioms Core.changed
#print axioms Core.saved
#print axioms Core.resume
end Alias29.U2752.LogHeap.Meter
