import SignLogCapPaidWitness2752
import SignLogCapIssuePeel2752
import SignSaltPath

/-! The paid launch peeled off the given trace to a successful halt
(docs/reduction/SignLogCapIssueTrace2752.md, O1). From the paying state, the decode
and the HT3 walk reach the HT2 request. The arrival at the halt, the actual
attached entry of the decoded state and the salt limbs since decoding are kept. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest Alias29.SignRetry
open SignerLog.Scan (ht3_run legacy_initial)
open Signer.Scan (Paying allCounts AttachedEntry)
open Signer.Scan.Attached.Route (Request SameSalt)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {z tree old u T : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

theorem launch_peel (x : ShrincsGolf.Input SignerLog.sub.sizes .sign)
    (init : z = initialState SignerLog.sub .sign x)
    (a : LogCap.ScanAt z tree h mark fs i j old)
    (sel : Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p)
    (pay : Paying old u i (h (SaltWire.index z h i)) p)
    (run : Arrived u h T) (halt : Issued.Halt SignerLog.History.im T) :
    ∃ d w, AttachedEntry z h old d (2^25-(i+1)) (26-(j+1)) (h (SaltWire.index z h i)) p ∧
      Arrived w h T ∧
      Request LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) .ht2 w ∧
      LogCap.Tables w ∧ SameSalt d w := by
  obtain ⟨d,decode,hit⟩ := a.attached sel pay
  obtain ⟨w,k,c,walk,_,_,out,path⟩ :=
    ht3_run hit a.carry.path.children a.carry.path.table.top
  have req := a.initial_request x (init.trans (legacy_initial x)) pay decode hit out path
  refine ⟨d,w,hit,peel_steps (peel_steps run halt decode) halt walk,req,?_,SameSalt.top out⟩
  exact allCounts.preserve a.carry.counts fun q hq =>
    LogCap.ht2_counts_word hit out q hq.bounds.1 hq.bounds.2

/-- `launch_peel`, also keeping the arrival from the paying state. -/
theorem launch_arrive (x : ShrincsGolf.Input SignerLog.sub.sizes .sign)
    (init : z = initialState SignerLog.sub .sign x)
    (a : LogCap.ScanAt z tree h mark fs i j old)
    (sel : Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p)
    (pay : Paying old u i (h (SaltWire.index z h i)) p)
    (run : Arrived u h T) (halt : Issued.Halt SignerLog.History.im T) :
    ∃ d w, AttachedEntry z h old d (2^25-(i+1)) (26-(j+1)) (h (SaltWire.index z h i)) p ∧
      Arrived u h w ∧ Arrived w h T ∧
      Request LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) .ht2 w ∧
      LogCap.Tables w ∧ SameSalt d w := by
  obtain ⟨d,decode,hit⟩ := a.attached sel pay
  obtain ⟨w,k,c,walk,_,_,out,path⟩ :=
    ht3_run hit a.carry.path.children a.carry.path.table.top
  have req := a.initial_request x (init.trans (legacy_initial x)) pay decode hit out path
  refine ⟨d,w,hit,.steps decode (.steps walk (.next rfl)),peel_steps (peel_steps run halt decode) halt walk,req,?_,SameSalt.top out⟩
  exact allCounts.preserve a.carry.counts fun q hq =>
    LogCap.ht2_counts_word hit out q hq.bounds.1 hq.bounds.2

#print axioms launch_peel
#print axioms launch_arrive
end Alias29.U2752.SignerLog.CapIssue
