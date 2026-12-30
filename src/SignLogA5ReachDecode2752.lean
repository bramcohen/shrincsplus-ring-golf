import SignLogA5ReachCounted2752
import SignLogA5ReachBudget2752

/-! Preserve the concrete decoder for the same charged traversal. See A5Reach2752.md. -/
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

theorem launchDecoded (x : ShrincsGolf.Input SignerLog.sub.sizes .sign)
    (init : z = initialState SignerLog.sub .sign x)
    (a : LogCap.ScanAt z tree h mark fs i j old)
    (sel : Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p)
    (pay : Paying old u i (h (SaltWire.index z h i)) p)
    (run : Arrived u h T) (halt : Issued.Halt SignerLog.History.im T) :
    ∃ d w, Steps SignerLog.image u 310 424 d ∧ AttachedEntry z h old d (2^25-(i+1)) (26-(j+1)) (h (SaltWire.index z h i)) p ∧
      Arrived u h w ∧ Arrived w h T ∧
      Request LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) .ht2 w ∧
      LogCap.Tables w ∧ SameSalt d w := by
  obtain ⟨d,decode,hit⟩ := a.attached sel pay
  obtain ⟨w,k,c,walk,_,_,out,path⟩ :=
    ht3_run hit a.carry.path.children a.carry.path.table.top
  have req := a.initial_request x (init.trans (legacy_initial x)) pay decode hit out path
  refine ⟨d,w,decode,hit,.steps decode (.steps walk (.next rfl)),peel_steps (peel_steps run halt decode) halt walk,req,?_,SameSalt.top out⟩
  exact allCounts.preserve a.carry.counts fun q hq =>
    LogCap.ht2_counts_word hit out q hq.bounds.1 hq.bounds.2

open Signer.Scan.Attached.Route (Ring)

theorem ringDecoded (x : ShrincsGolf.Input SignerLog.sub.sizes .sign)
    (init : z = initialState SignerLog.sub .sign x)
    (a : LogCap.ScanAt z tree h mark fs i j old)
    (sel : Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p)
    (pay : Paying old u i (h (SaltWire.index z h i)) p)
    (run : Arrived u h T) (halt : Issued.Halt SignerLog.History.im T)
    (no : ¬ Reaches u h (LogCap.Cut (LogCap.Ready z tree h mark) (i+1) (j+1))) :
    ∃ d R, Steps SignerLog.image u 310 424 d ∧ AttachedEntry z h old d (2^25-(i+1)) (26-(j+1)) (h (SaltWire.index z h i)) p ∧
      Arrived u h R ∧ Arrived R h T ∧
      Ring LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) R ∧ allCounts (Bitmap.mem R) ∧
      SameSalt d R := by
  obtain ⟨d,w2,decode,att,a2,r2,req2,tab2,salt⟩ := launchDecoded x init a sel pay run halt
  obtain ⟨_,v2,_,_,_,c2,hand2,req1,b2,r2',s2⟩ :=
    installedLayer a LogCap.installed a2 r2 halt no req2 tab2
  obtain ⟨_,v1,_,_,_,c1,hand1,req0,b1,r1,s1⟩ :=
    installedLayer a LogCap.installed b2 r2' halt no req1 (handoff_counts hand2 c2)
  obtain ⟨_,v0,_,_,_,c0,hand0,ring,b0,r0,s0⟩ :=
    installedLayer a LogCap.installed b1 r1 halt no req0 (handoff_counts hand1 c1)
  exact ⟨d,v0,decode,att,b0,r0,ring,handoff_counts hand0 c0,salt.trans (s2.trans (s1.trans s0))⟩

#print axioms launchDecoded
#print axioms ringDecoded
end Alias29.U2752.SignerLog.CapIssue
