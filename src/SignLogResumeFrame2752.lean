import SignLogToHT22752
import SignLogResumeWrite2752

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

theorem packed_pos (d : Stores.Decoded u p) : (u.getMem 4320).toNat = Keys.pos p := by
  have := p.1.isLt
  have := p.2.1.isLt
  have := p.2.2.1.isLt
  have := p.2.2.2.isLt
  rw [d.packed,Stores.packCoords]
  simp only [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show p.1.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.2.1.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.2.2.1.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.2.2.2.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.2.1.val <<< 9 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show p.2.2.1.val <<< 19 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (show p.2.2.2.val <<< 28 < 2^64 by rw [Nat.shiftLeft_eq]; omega)]
  unfold Keys.pos
  rw [← Keys.pos_or _ _ _ _ (by omega) (by omega) (by omega)]
  simp only [Nat.or_assoc,Nat.or_comm]

def RetryAddress (q : Word) : Prop :=
  RetryWord q ∨ Refusal.Region q ∨ q ∈ [16,24,0x18d0,0x18d8,0x1910,0x1918,0x1920,4320]

structure RetryFrame (v t : MachineState) : Prop where
  stack : t.getReg .x2 = 0x18d0
  mem : ∀ q, RetryAddress q → t.getMem q = v.getMem q

theorem HT2Entry.retryData (hit : HT2Entry entry h st s u v n k a p)
    (live : Live' entry h mark inv (n+1) (k+1) st s) (record : Records inv)
    (fr : RetryFrame v t) : RetryData s t n k st := by
  refine ⟨fr.stack,?_,?_,fun q w => (fr.mem q (.inl w)).trans (hit.keep q (.inl w)),?_⟩
  · rw [fr.mem _ (.inr (.inr (by decide))),hit.output.frame _ (by unfold HT3.Protected; decide)]
    exact hit.decoded.paid
  · rw [fr.mem _ (.inr (.inr (by decide))),hit.output.frame _ (by unfold HT3.Protected; decide)]
    exact hit.decoded.counter
  · exact Both.frame ⟨(hit.records live record).1,hit.log⟩ fun q hq => fr.mem q (.inr (.inl hq))

theorem HT2Entry.savedFor (hit : HT2Entry entry h st s u v n k a p)
    (fr : RetryFrame v t) (f : Stage) : SavedFor t p f := by
  have keep (q : Word) (hq : q ∈ [0x1910,0x1918,0x1920,4320]) : t.getMem q = u.getMem q := by
    refine (fr.mem q (.inr (.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))))).trans
      (hit.output.frame _ ?_)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> unfold HT3.Protected <;> decide
  cases f <;> simp only [SavedFor]
  · rw [keep _ (by decide),packed_pos hit.decoded.coords]
  · rw [keep _ (by decide),packed_pos hit.decoded.coords]
  · exact ⟨(keep _ (by decide)).trans hit.decoded.pair,(keep _ (by decide)).trans hit.decoded.bit⟩
  · exact (keep _ (by decide)).trans hit.decoded.row

end Alias29.U2752.SignerLog.Scan
