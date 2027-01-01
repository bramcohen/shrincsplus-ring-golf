import SignLogCapWalkReturn2752
import SignLogCapWalkBucket2752
import SignLogCapWalkBank2752
import SignLogCapWalkLeg2752

/-! Price both exits of the indexed operation. Publication includes
the END increment. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.Stores.Owner (Height)
open Signer.Scan.Stores.Owner.LogRows (attempt)
open LogHeads.Append (Accept Chain pointer bucket parent)
open LogHeads.Bucket (Site)
open LogHeads.Bucket.Site (Inserted finishOwner)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {l : Tree} {h : Height} {s : MachineState} {d : Word} {xs : List Word}

theorem publish (q : Hash) (height : h.seek = l.seek) (pc : s.pc = l.seek+528)
    (span : TopSeek.Span (s.getReg .x4) 64) (near : parent s = s.getReg .x6)
    (chain : Chain s (bucket s) xs d) (mode : s.getReg .x7 = 0) :
    (∃ t, Leg q s ((Site.owner l).returned t) 0 2571 ∧
      Inserted (.owner l) s t d ∧ Accept s xs 256 ∧ (xs ++ [s.getReg .x8]).length ≤ 256) ∨
    (∃ t, Leg q s t 0 2568 ∧ t.pc = h.miss ∧ t.mem = s.mem ∧
      RegsPreserved [.x1,.x9,.x16,.x17,.x18,.x19] s t ∧ ¬ Accept s xs 256) := by
  obtain ⟨t,k,run,bound,out⟩ := attempt (h := h) (by rw [height]; exact pc) span near chain
  rcases out.exit with ⟨ok,sz,atEnd,mem⟩ | ⟨bad,miss,mem⟩
  · rw [height] at atEnd
    have ins : Inserted (.owner l) s t d := by
      refine ⟨?_,out.regs,mem⟩
      change t.pc = l.seek + 528 + 48
      rw [atEnd,BitVec.add_assoc]
      rfl
    have next := finishOwner ins.pc (by rw [ins.regs .x4 (by decide)]; exact span)
      ((ins.regs .x7 (by decide)).trans mode)
    exact .inl ⟨t,(Leg.steps q (run.trans next)).weaken le_rfl (by omega),ins,ok,sz⟩
  · exact .inr ⟨t,(Leg.steps q run).weaken le_rfl bound,miss,mem,out.regs,bad⟩

#print axioms publish
end Alias29.U2752.LogCap.OwnerWalk
