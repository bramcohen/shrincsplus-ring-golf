import SignLogSkipRun2752
import Uniform2752IssuedFrame
import SignImagePlan2752

/-! The skip decision of a refreshed frame and the physical loop on the
same digest. This includes the entire no-selection suffix, with one block
per remaining digest and no block charged on failure. -/

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest hiding Outside
open Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place pick)
open Alias29.U2752.Signer.Scan (Outside Invariant Records halt)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Keys (LogInv)
open DigestGate (ticks)
open Uniform2752.Refresh
open Uniform2752.Loop (issuedOf baseOf)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.GiveUp.Phys (selectPhys jobPhys bridgePhys)
open Alias29.Contest.SaltWire (seed Salt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] seed SaltWire.index SaltWire.hide

variable {entry s : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {n k : ℕ} {st : St} {D : Finset Query} {keep : BitVec 256 → Set D} {x : Env D (2^25)} {o : Fresh D}
  {m : Message} {T : Tariff} {Out : Type}

/-- The scan and comparison frame agree on the digest, skip, updated tape,
one-query trace and debit. The selective repaint may keep any set. -/
theorem skip_frame (live : Live' entry h mark inv (n+1) (k+1) st s)
    (read : Visible entry n (refresh keep n x o) h)
    (loaded : Loop.Loaded entry m) (fee : T.skip = 1)
    (visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out))
    (locked : Set D) (records : ∀ p, pick mark o.1 = some p → Records inv)
    (miss : selectPhys mark st.1 o.1 = none) :
    let q := SaltWire.index entry h (2^25 - (n+1))
    let loop := bridgePhys T mark visit m entry (SaltWire.hide entry h)
    let next := (st.1, Function.update st.2 (pos (2^25) n) o.1)
    h q = o.1 ∧ PhysSelect.kind mark st.1 o.1 = .skip ∧
    Refresh.frame (jobPhys mark visit) entry n st.1 locked x o = .skip st.1 ∧
    issuedOf (jobPhys mark visit) m (baseOf entry h) (2^25) h n st.1 = [q] ∧
    loop.charge n k st o.1 = 1 ∧ loop.visit n k st o.1 = .skip next ∧
    ∃ u j c, SkipRun entry h mark inv n k st s u j c ∧
      (pick mark o.1 = none → j = 2 ∧ c = 2) ∧
      (2^25 - n < Alias29.U2752.SignerLog.Cap.bound (15 - (k+1)) →
        Live' entry h mark inv n (k+1) next u) := by
  intro q loop next
  have hn : n < 2^25 := live.1.fuel.2
  have answer : h q = o.1 := by
    have eq := read.salt (pos (2^25) n) (by simp only [pos]; omega)
    rw [current, SaltWire.index] at eq
    unfold q
    rw [SaltWire.index, read.outside _ (seed_out entry)]
    exact eq
  obtain ⟨cost, decision⟩ :=
    Phys.bridgePhys_skip loaded T mark visit (SaltWire.hide entry h) hn k st o.1 miss
  refine ⟨answer, (History.kind_skip _ _ _).mpr miss, ?_, ?_, cost.trans fee, decision, ?_⟩
  · simp only [Refresh.frame, Refresh.attempt, current, jobPhys, miss]
  · rw [issuedOf, Loop.nonce_index loaded (by decide) h n hn, answer]
    simp only [jobPhys, miss, q]
  · have run := skip_run live
    change (∀ p, pick mark (h q) = some p → Records inv) → selectPhys mark st.1 (h q) = none →
      ∃ u j c, SkipRun entry h mark inv n k st s u j c at run
    rw [answer] at run
    obtain ⟨u,j,c,path⟩ := run records miss
    refine ⟨u,j,c,path,?_,?_⟩
    · intro no
      apply path.direct
      rw [answer]
      exact no
    · intro more
      have again := path.again live.2 more
      rw [answer] at again
      exact again

/-- A direct miss needs no history-table hypothesis. Its suffix after
the two comparisons takes exactly two instructions and two cycles. -/
theorem skip_none_run (live : Live' entry h mark inv (n+1) (k+1) st s)
    (miss : pick mark (h (SaltWire.index entry h (2^25 - (n+1)))) = none) :
    ∃ u, SkipRun entry h mark inv n k st s u 2 2 := by
  obtain ⟨u,j,c,run⟩ := skip_run live
    (by intro p hit; rw [miss] at hit; cases hit) (by unfold selectPhys; rw [miss]; rfl)
  obtain ⟨rfl, rfl⟩ := run.direct miss
  exact ⟨u,run⟩

/-- Each skip charges one block, retains the history and spends no slot. The scan rejects
once the next index reaches the cap, after `d ≤ n+1` digest blocks; the final three
instructions reject without any additional query. -/
theorem skipped_suffix (live : Live' entry h mark inv (n+1) (k+1) st s)
    (records : Records inv)
    (miss : ∀ d, d < n+1 → selectPhys mark st.1
      (h (SaltWire.index entry h (2^25 - (d+1)))) = none) :
    ∃ last j c d, d ≤ n+1 ∧ last.pc = 0x136c ∧ LogInv st.1 last ∧
      (∀ p, Outside p → last.getMem p = s.getMem p) ∧
      j ≤ 396 * d + 3 ∧ c ≤ 555 * d + 3 ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+j) s) =
        ⟨.failure,halt last,c,d⟩ := by
  induction n generalizing st s with
  | zero =>
    let a := h (SaltWire.index entry h (2^25 - (0+1)))
    have ht := Alias29.U2752.Signer.Plan.ticks_le a
    obtain ⟨t,j,c,run⟩ := skip_run live (fun _ _ => records) (miss 0 (by decide))
    obtain ⟨le,cap⟩ := run.bounded
    have stop : ¬ 2^25 - 0 < Alias29.U2752.SignerLog.Cap.bound (15 - (k+1)) := by
      have := Alias29.U2752.SignerLog.Cap.bound_le (15 - (k+1))
      omega
    exact ⟨t,75 + ticks a + j,234 + ticks a + c,1,le_rfl,run.last stop,run.log live.2,run.outside,
      by omega, by omega, run.rejected stop⟩
  | succ n ih =>
    let a := h (SaltWire.index entry h (2^25 - (n+1+1)))
    have ht := Alias29.U2752.Signer.Plan.ticks_le a
    obtain ⟨t,j,c,run⟩ := skip_run live (fun _ _ => records) (miss (n+1) (by omega))
    obtain ⟨le,cap⟩ := run.bounded
    by_cases more : 2^25 - (n+1) < Alias29.U2752.SignerLog.Cap.bound (15 - (k+1))
    · obtain ⟨last,i,b,d,hd,pc,log,keep,hi,hb,tail⟩ :=
        ih (run.again live.2 more) (fun d hd => miss d (by omega))
      refine ⟨last,i + (72 + ticks a + j),231 + ticks a + c + b,d+1,by omega,pc,log,
        fun p hp => (keep p hp).trans (run.outside p hp), by omega, by omega, fun fuel => ?_⟩
      rw [← Nat.add_assoc, run.run, tail]
      simp only [Execution.charge, Nat.add_comm 1, a]
    · exact ⟨t,75 + ticks a + j,234 + ticks a + c,1,by omega,run.last more,run.log live.2,
        run.outside, by omega, by omega, run.rejected more⟩

#print axioms skip_frame
#print axioms skip_none_run
#print axioms skipped_suffix
end Alias29.U2752.SignerLog.Scan
