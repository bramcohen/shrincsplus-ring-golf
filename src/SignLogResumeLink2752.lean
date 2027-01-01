import SignLogResumeWrite2752
import SignLogJoin2752
import SignLogExitLink2752
import SignLogWrite2752

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Keys (LogInv)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {j n k : Nat} {st : St} {p : Place} {f : Stage}

theorem Live'.resume_link (live : Live' entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (pc : t.pc = 0x1450) (state : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a → t.getMem a = s.getMem a)
    (ok : Both ((p,f)::st.1) t) (hn : 0 < n) (hk : 0 < k) :
    ∃ v st', ExitLink image h t v 32 ∧
      Live' entry h mark (savedHistory entry h) n k st' v ∧ st'.1 = (p,f)::st.1 := by
  let a := h (SaltWire.index entry h (2^25 - (n+1)))
  let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
  have run := retry_steps' pc state (by omega) (Nat.sub_le _ _) ix
  have logt : LogInv next.1 (tested (resumed (atResume t)) (2^25 - n)) := by
    apply ok.log.frame
    intro i hi
    apply resumed_mem (atResume t)
    right
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have bound := live.1.fuel.2
  have d : Saved entry h t := (saved_iff.mp live.1.tables).1.keep keep
  have data : ResumeData entry h mark (savedHistory entry h) n k next t := by
    refine ⟨?_, ?_, d.message, d.lo, d.hi, ?_, ?_, ?_⟩
    · change ((p,f)::st.1).length + k = 26
      rw [List.length_cons]
      have := live.1.length
      omega
    · intro i hi
      change Function.update st.2 (Refresh.pos (2^25) n) a i = _
      by_cases same : i = Refresh.pos (2^25) n
      · rw [same, Function.update_self]
        rfl
      · rw [Function.update_of_ne same]
        have ne : i.val ≠ 2^25 - (n+1) := fun e => same (Fin.ext e)
        exact live.1.tape i (by omega)
    · intro i hi
      refine Eq.trans ?_ (live.1.target.table i hi)
      unfold MachineState.getWord32
      rw [keep _ (.inr ?_)]
      rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)]
      omega
    · intro x
      rw [keep _ (.inl (by split <;> decide))]
      exact live.1.target.tokens x
    · intro m eq
      exact ⟨t,d,ok.bitmap,eq⟩
  exact ⟨_,next,ExitLink.steps run,
    ⟨data.live state (fun _ => rfl) paid ix ⟨hn,by omega⟩ hk,logt⟩,rfl⟩

end Alias29.U2752.SignerLog.Scan

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Keys (LogInv)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {j n k : Nat} {st : St} {p : Place} {f : Stage}

variable {v : MachineState}

theorem RetryData.finish (d : RetryData s t n k st)
    (live : Live' entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (hn : 0 < n) (hk : 0 < k)
    (steps : Steps image t j j v) (pc : v.pc = 0x1450) (stack : v.getReg .x2 = 0x18d0)
    (both : Both ((p,f)::st.1) v)
    (frame : ∀ q, ¬ Refusal.Region q → v.getMem q = t.getMem q)
    {b : ℕ} (bound : j + 32 ≤ b) : Resumed entry h n k st mark p f t b := by
  have paid : (v.getMem 0x18d8).toNat + k = 26 := by
    rw [frame _ (fun e => absurd (region_band e) (by decide))]
    exact d.paid
  have ix : v.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n) :=
    (frame _ (fun e => absurd (region_band e) (by decide))).trans d.counter
  obtain ⟨u,next,link,again,hist⟩ := live.resume_link pc stack paid ix
    (fun q w => (frame _ (retry_out w)).trans (d.keep q w)) both hn hk
  exact ⟨u,next,((ExitLink.steps steps).trans link).weaken bound,again,hist⟩

theorem RetryData.failure (d : RetryData s t n k st)
    (live : Live' entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (hn : 0 < n) (hk : 0 < k) (site : FailureAt' t p f) :
    Resumed entry h n k st mark p f t 45 := by
  have len := live.1.length
  obtain ⟨j,le,v,run,pc,stack,both,frame⟩ := write site d.stack d.both (by omega)
  exact d.finish live hn hk run pc stack both frame (by omega)

theorem RetryData.refusal (d : RetryData s t n k st)
    (live : Live' entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (hn : 0 < n) (hk : 0 < k) (r : Refusal.Row)
    (pc : t.pc = r.stop) (four : t.getReg .x10 = 4)
    (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller)
    (saved : SavedFor t p (failedStage r)) :
    Resumed entry h n k st mark p (failedStage r) t 54 := by
  have len := live.1.length
  obtain ⟨v,run,done,stack,_,_,both,frame⟩ :=
    write_refusal r pc four base link d.stack saved d.both (by omega)
  exact d.finish live hn hk run done stack both frame (by have := r.extra_le; omega)

end Alias29.U2752.SignerLog.Scan
