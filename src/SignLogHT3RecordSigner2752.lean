import SignLogHT3RecordResume2752
import SignLogHT3SlotSigner2752
import SignLogCapTopBack2752
import HT3Workspace2752

/-! See docs/reduction/SignLogHT3RecordSigner2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open HT3
open HT3Walk.Bank (Live Whole)
open SignerLog (sub image matched_blocks top_call_code)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {z : FrameFive.Sizes} {x : ShrincsGolf.Input sub.sizes .sign}

theorem marked (pc : t.pc = 0x1010)
    (hit : FixedBatch.Checked.Certified (initialState sub .sign x) 0x1010 t) :
    ∃ mark : Mark, LogCap.TopBack (initialState sub .sign x) t mark t := by
  by_cases zero : t.getReg .x10 = 0
  · exact ⟨Root.mark t 0 0, LogCap.top_zero pc zero⟩
  obtain ⟨u,m,n,i,j,out,read,frame,stack⟩ := hit zero
  exact ⟨Root.mark u i j, LogCap.top_accept out read ⟨stack,frame.startup⟩ frame⟩

theorem record_segment (pc : s.pc = 0x5cb8)
    (p : Grandchild.Installed s 0x1010) (hdr : FrameFive.Header s)
    (v : FrameFive.Input s z) (a : Resume.Ready .four s) (d : Resume.Ready .three s)
    (live : Live (initialState sub .sign x) s 5) (whole : Whole s 5) (h : Hash) :
    ∃ tree mark, FixedSegment image h (LogCap.TopBack (initialState sub .sign x) tree mark)
      s (Resume.blocks z) (ordinary z) := by
  obtain ⟨t,y,c,r,hit,le,path⟩ := Resume.record_reach (entry := initialState sub .sign x)
    matched_blocks top_call_code pc p hdr v a d ⟨live,whole⟩ h
  obtain ⟨mark,post⟩ := marked r.pc hit
  have hi := r.blocks
  have price := (allowance z).2.1
  refine ⟨t,mark,?_⟩
  have budget : c.steps + 17*c.blocks + 0 ≤ ordinary z := by omega
  refine FixedSegment.weaken (path.bind (b' := 0) (o' := 0) ?_) hi budget
  rintro _ rfl
  exact .next post

#print axioms marked
#print axioms record_segment
end Alias29.U2752.SignerLog.HT3Return
