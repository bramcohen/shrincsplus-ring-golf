import SignLogResumeSaved2752
import SignLogRetryRoute2752

/-! See docs/reduction/SignLogRetryImports2752.md. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Keys (LogInv)
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t u v : MachineState} {h : Hash} {n k : ℕ}
    {mark : Mark} {p : Place} {a : BitVec 256} {inv : Invariant} {st : St}


open Uniform2754.Calls.Digest (Stage)

variable {tree w : MachineState} {f : Stage} {b : ℕ}

theorem HT2Entry.resume_path (hit : HT2Entry entry h st s u w n k a p)
    (live : Live' entry h mark (withMemory entry h (SavedPath.projection tree))
      (n+1) (k+1) st s)
    (path : FailurePrefix h w f b) (hn : 0 < n) (hk : 0 < k) :
    ∃ t y, ExitLink image h w t b ∧
      Live' entry h mark (withMemory entry h (SavedPath.projection tree)) n k y t ∧
      y.1 = (p,f)::st.1 := by
  obtain ⟨t,j,link,room,pc,fr,kept⟩ := path.path
  have data : SavedPath.Data tree s := SavedPath.projected.mp live.1.tables.2
  have dt : SavedPath.Data tree t :=
    (hit.output.saved (hit.decoded.saved data)).transfer kept
  have d := hit.retryData live (records_withMemory _ _ _) fr
  have len := live.1.length
  have site : FailureAt' t p f := ⟨pc,hit.savedFor fr f⟩
  obtain ⟨l,le,v,run,done,stack,both,frame⟩ := write site d.stack d.both (by omega)
  have saved : SavedPath.Data tree v := by
    apply dt.transfer
    intro q hq
    refine frame q fun mem => ?_
    have band := region_band mem
    have hr := SavedPath.retained _ hq
    unfold Retained at hr
    omega
  have paid : (v.getMem 0x18d8).toNat + k = 26 := by
    rw [frame _ (fun e => absurd (region_band e) (by decide))]
    exact d.paid
  have ix : v.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n) :=
    (frame _ (fun e => absurd (region_band e) (by decide))).trans d.counter
  obtain ⟨z,next,restore,again,hist⟩ := live.resume_saved done stack paid ix
    (fun q w => (frame _ (retry_out w)).trans (d.keep q w)) saved both hn hk
  exact ⟨z,next,((link.trans (ExitLink.steps run)).trans restore).weaken (by omega),again,hist⟩

end Alias29.U2752.SignerLog.Scan

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {s t w u entry tree : MachineState} {h : Hash} {p : Place}
    {n k j b : ℕ} {st : St} {a : BitVec 256} {mark : Mark}

theorem HT2Entry.resume_refusal (hit : HT2Entry entry h st s u w n k a p)
    (live : Live' entry h mark (withMemory entry h (SavedPath.projection tree))
      (n+1) (k+1) st s)
    (r : Refusal.Row) (path : ExitLink image h w t j) (room : j + 54 ≤ b)
    (pc : t.pc = r.stop) (four : t.getReg .x10 = 4)
    (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller)
    (fr : RetryFrame w t) (keep : ∀ q, SavedPath.region q → t.getMem q = w.getMem q)
    (hn : 0 < n) (hk : 0 < k) :
    ∃ v y, ExitLink image h w v b ∧
      Live' entry h mark (withMemory entry h (SavedPath.projection tree)) n k y v ∧
      y.1 = (p,failedStage r)::st.1 :=
  hit.resume_path live (refusal_prefix r path room pc four base link fr keep) hn hk

end Alias29.U2752.SignerLog.Scan
