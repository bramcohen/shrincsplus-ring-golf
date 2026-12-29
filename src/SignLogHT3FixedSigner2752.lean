import SignLogHT3FixedFrames2752
import SignLogHT3FixedResume2752
import SignLogMatchedBlocks
import SignLogTopCallCode

/-! See docs/reduction/SignLogHT3FixedSigner2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open Keygen.RootPackets (Pair)
open SignerLog (image matched_blocks top_call_code)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

abbrev Result := MachineState → Option Pair → ExecCost → Prop

def Exact (h : Hash) (s : MachineState) (limit : Nat) (P : Result) : Prop :=
  ∃ t x c, P t x c ∧ c.steps ≤ limit ∧
    FixedSegment image h (Eq t) s c.blocks (c.steps + 17*c.blocks)

variable {s : MachineState} {h : Hash} {limit cap : Nat} {P : Result}

theorem Exact.bind {Q : MachineState → Prop} {B O : Nat} (run : Exact h s limit P)
    (finish : ∀ t x c, P t x c → c.steps ≤ limit →
      FixedSegment image h (Eq t) s c.blocks (c.steps + 17*c.blocks) →
      Q t ∧ c.blocks ≤ B ∧ c.steps + 17*c.blocks ≤ O) :
    FixedSegment image h Q s B O := by
  obtain ⟨t,x,c,r,le,path⟩ := run
  obtain ⟨post,blocks,cycles⟩ := finish t x c r le path
  exact (path.bind (b' := 0) (o' := 0) (fun _ eq => .next (eq ▸ post))).weaken blocks cycles

theorem Exact.segment (run : Exact h s limit P)
    (bound : ∀ t x c, P t x c → c.blocks ≤ cap) :
    FixedSegment image h (fun t => ∃ x c, P t x c) s cap (limit + 17*cap) := by
  apply run.bind
  intro t x c r le _
  have hi := bound _ _ _ r
  exact ⟨⟨x,c,r⟩,hi,Nat.add_le_add le (Nat.mul_le_mul_left 17 hi)⟩

theorem last {g : Loop.Layout} {m n d : Nat}
    (pc : s.pc = 0x5cb8) (v : Loop.Input g 0x92040 m s)
    (ctx : Last.Context s g 0x1010 d n) (hash : Hash) :
    Exact hash s (Last.limit g n) (Last.Exit image 0x5808 0x1010 g m n s) :=
  FixedBatch.last matched_blocks top_call_code pc v ctx hash

theorem before {z : Before.Counts} (pc : s.pc = 0x5cb8)
    (p : Before.Initial s 0x1010) (a : Before.Incoming s z) (closed : Before.Closed s z)
    (hash : Hash) :
    Exact hash s (Before.limit z) (Before.Exit image 0x5808 0x1010 z s) :=
  FixedBatch.before matched_blocks top_call_code pc p a closed hash

theorem pending {z : Before.Counts} (pc : s.pc = 0x5cb8)
    (p : Before.Initial s 0x1010) (a : Before.Incoming s z) (d : PendingRead.Ready s)
    (hash : Hash) :
    Exact hash s (PendingRead.limit z) (PendingRead.Ended 0x1010 (21549-z.k)) :=
  PendingRead.fixed_reach matched_blocks top_call_code pc p a d hash

theorem grandchild {z : Grandchild.Sizes} (pc : s.pc = 0x5cb8)
    (p : Grandchild.Installed s 0x1010) (a : Grandchild.Input s z)
    (closed : Grandchild.Closed s z) (hash : Hash) :
    Exact hash s (Grandchild.limit z) (PendingRead.Ended 0x1010 (23041-z.k)) :=
  Grandchild.fixed_reach matched_blocks top_call_code pc p a closed hash

theorem five {z : FrameFive.Sizes} (pc : s.pc = 0x5cb8)
    (p : Grandchild.Installed s 0x1010) (hdr : FrameFive.Header s)
    (v : FrameFive.Input s z) (four : FrameFive.Closed s z) (three : FrameFive.Third s z)
    (hash : Hash) :
    Exact hash s (FrameFive.limit z) (PendingRead.Ended 0x1010 (24533-z.k)) :=
  FrameFive.fixed_reach matched_blocks top_call_code pc p hdr v four three hash

theorem resume {z : FrameFive.Sizes} (pc : s.pc = 0x5cb8)
    (p : Grandchild.Installed s 0x1010) (hdr : FrameFive.Header s)
    (v : FrameFive.Input s z) (a : Resume.Ready .four s) (d : Resume.Ready .three s)
    (hash : Hash) :
    Exact hash s (Resume.limit z) (PendingRead.Ended 0x1010 (Resume.blocks z)) :=
  Resume.fixed_reach matched_blocks top_call_code pc p hdr v a d hash

#print axioms Exact.bind
#print axioms Exact.segment
#print axioms last
#print axioms before
#print axioms pending
#print axioms grandchild
#print axioms five
#print axioms resume
end Alias29.U2752.SignerLog.HT3Return
