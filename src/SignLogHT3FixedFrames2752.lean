import SignLogHT3FixedPending2752
import HT3FrameFiveKeygen2752

/-! See docs/reduction/SignLogHT3FixedFrames2752.md. -/
namespace Alias29.U2752.HT3.Grandchild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (Initial Slots Incoming)
open PendingRead (cur Address Ready)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s : MachineState} {im : Image} {b ra : Word} {z : Sizes}

theorem fixed_reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (a : Input s z) (closed : Closed s z) :
    FixedBatch.Run im s ra (limit z) (23041-z.k) := by
  obtain ⟨init,before,heap,same⟩ := p.previous
  have price : 23041-z.k = z.layout.cap + (21549-z.k) := by
    change _ = 1492 + (21549-z.k)
    have := z.two
    omega
  rw [price]
  refine FixedBatch.Run.batch_then code pc (a.batch p.initial (header heap same)) ?_
  intro t ys c out
  obtain ⟨here,v,mem⟩ := transfer heap same p.initial a out
  obtain ⟨u,st,dest,q,_⟩ := seek code here v (mem.closed closed)
  have later := PendingRead.fixed_reach code ret dest q.initial q.input q.ready
  rw [same_limit] at later
  exact FixedBatch.Run.pre st later le_rfl

#print axioms fixed_reach
end Alias29.U2752.HT3.Grandchild

namespace Alias29.U2752.HT3.FrameFive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (loc)
open Grandchild (Installed)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

open Keygen.RootPackets (Pair)
open Alias29.Images.Pk (root)
open OracleComp

variable {s : MachineState} {im : Image} {b ra : Word} {z : Sizes}

theorem fixed_reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (h : Header s)
    (v : Input s z) (four : Closed s z) (three : Third s z) :
    FixedBatch.Run im s ra (limit z) (24533-z.k) := by
  have price : 24533-z.k = z.layout.cap + (23041-z.k) := by
    change _ = 1492 + (23041-z.k)
    have := z.two
    omega
  rw [price]
  refine FixedBatch.Run.batch_then code pc (v.batch p h) ?_
  intro t ys c out
  obtain ⟨u,st,here,installed,le,a,closed⟩ := handoff code p h v four three out
  have next := Grandchild.fixed_reach code ret here installed a closed
  rw [same_limit] at next
  exact FixedBatch.Run.pre st next le_rfl

#print axioms fixed_reach
end Alias29.U2752.HT3.FrameFive
