import SignLogResumeLink2752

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


theorem region_band {q : Word} (mem : Refusal.Region q) :
    0x58000 ≤ q.toNat ∧ q.toNat < 0x70000 := by
  rcases mem with h | h | ⟨i,hi,rfl⟩
  · omega
  · omega
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

theorem retry_out {q : Word} (w : RetryWord q) : ¬ Refusal.Region q := by
  intro mem
  have h := region_band mem
  rcases w with w | hi
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact absurd h (by decide)
  · omega

structure RetryData (s t : MachineState) (n k : ℕ) (st : St) : Prop where
  stack : t.getReg .x2 = 0x18d0
  paid : (t.getMem 0x18d8).toNat + k = 26
  counter : t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n)
  keep : ∀ q, RetryWord q → t.getMem q = s.getMem q
  both : Both st.1 t

variable {v : MachineState}

def Resumed (entry : MachineState) (h : Hash) (n k : ℕ) (st : St)
    (mark : Mark) (p : Place) (f : Stage) (t : MachineState) (budget : ℕ) : Prop :=
  ∃ v st', ExitLink image h t v budget ∧
    Live' entry h mark (savedHistory entry h) n k st' v ∧ st'.1 = (p,f)::st.1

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
