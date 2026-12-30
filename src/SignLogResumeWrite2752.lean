import SignLogWrite2752
import SignLogExitLink2752
import SignHistoryRetry
import SignLogPaid2752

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

#print axioms region_band
end Alias29.U2752.SignerLog.Scan
