import SignLogJoin2752
import SignLogWrite2752

/-! The failed paid visit from its failure site through the retry join
(FSOwnerImage2752 §3), including both exhaustion cases. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.Refusal (Row)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {mark : Mark}
  {n k : Nat} {st : St} {p : Place} {f : Stage}

private theorem outside_history {a : Word} (far : a.toNat < 0x58000 ∨ 0xff6000 ≤ a.toNat) :
    ¬ Refusal.Region a := by
  rintro (h | h | ⟨i,hi,eq⟩)
  · omega
  · omega
  · rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at far
    omega

private theorem retry_outside {a : Word} (word : RetryWord a) : ¬ Refusal.Region a := by
  apply outside_history
  rcases word with low | high
  · left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at low
    rcases low with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · exact .inr high

/-- A paid miss records its stage, then either rejects or reaches the
next live state with the refreshed salt in the tape. -/
theorem Live'.failed (live : Live' entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (site : FailureAt' t p f) (base : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a ∨ Refusal.Region a → t.getMem a = s.getMem a) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece image h (after' entry h mark (savedHistory entry h) n k (.retry next)) t 0 := by
  have old : Both st.1 s := ⟨(saved_iff.mp live.1.tables).2, live.2⟩
  have ok : Both st.1 t := old.frame (fun a ha => keep a (.inr ha))
  have room : st.1.length < 26 := by have := live.1.length; omega
  obtain ⟨_,_,u,steps,pc,sp,updated,frame⟩ := write site base ok room
  have paid' : (u.getMem 0x18d8).toNat + k = 26 := by
    rw [frame _ (outside_history (by decide))]
    exact paid
  have ix' : 0 < k → u.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n) := by
    rw [frame _ (outside_history (by decide))]
    exact ix
  obtain ⟨_,path⟩ := live.retryJoin pc sp paid' ix'
    (fun a ha => (frame _ (retry_outside ha)).trans (keep a (.inl ha))) updated.bitmap updated.log
  exact ⟨_, .steps steps path⟩

/-- A local status four follows the same failed-visit continuation.
The caller supplies the saved values at the status test, before dispatch. -/
theorem Live'.refused (live : Live' entry h mark (savedHistory entry h) (n+1) (k+1) st s)
    (r : Row) (pc : t.pc = r.stop) (four : t.getReg .x10 = 4)
    (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller)
    (stack : t.getReg .x2 = 0x18d0) (saved : SavedFor t p (failedStage r))
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a ∨ Refusal.Region a → t.getMem a = s.getMem a) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,failedStage r)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece image h (after' entry h mark (savedHistory entry h) n k (.retry next)) t 0 := by
  obtain ⟨u,steps,miss⟩ := r.refused pc four base link
  have mem (a : Word) : u.getMem a = t.getMem a := congrFun miss.mem a
  have site : FailureAt' u p (failedStage r) := by
    refine ⟨miss.pc.trans (by cases r <;> rfl),?_⟩
    cases r <;> simp only [failedStage, SavedFor, mem] <;> exact saved
  obtain ⟨_,path⟩ := live.failed site ((miss.regs .x2 (by decide)).trans stack)
    (by rw [mem]; exact paid) (by rw [mem]; exact ix)
    (fun a ha => (mem a).trans (keep a ha))
  exact ⟨_, .steps steps path⟩

#print axioms Live'.failed
#print axioms Live'.refused
end Alias29.U2752.SignerLog.Scan
