import SignLogJoin2752
import SignLogWrite2752
import SignLogRefusalRegionOutside
import SignVisitRoute

/-! Carry saved memory through a failed visit on the failure-log image.
Only a continuing retry needs the extra words. Both exhaustion branches
remain available without any assumption about the saved tree. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan
open Refusal (Row Region)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t u : MachineState} {h : Hash} {mark : Mark}
    {n k j : Nat} {st : St} {p : Place} {f : Stage}
    {P : Projection} {A : Word → Prop}

/-- Words required at the failure cut, before the handler writes the
bitmap or log. A is the support of the extra memory projection. -/
structure FailureFrame (A : Word → Prop) (n k : Nat) (s t : MachineState) : Prop where
  stack : t.getReg .x2 = 0x18d0
  paid : (t.getMem 0x18d8).toNat + k = 26
  index : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n)
  keep : ∀ x, RetryWord x ∨ Region x → t.getMem x = s.getMem x
  extra : 0 < k → 0 < n → ∀ x, A x → t.getMem x = s.getMem x

private theorem retry_word {x : Word} (word : RetryWord x) : ¬ Region x := by
  apply Region.outside_of_bounds
  rcases word with small | high
  · left
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · exact .inr high

private theorem before_write
    (live : Live' entry h mark (withMemory entry h P) (n+1) (k+1) st s)
    (frame : FailureFrame A n k s t) : Both st.1 t ∧ st.1.length < 26 := by
  have old : Both st.1 s := ⟨(saved_iff.mp live.1.tables.1).2,live.2⟩
  have := live.1.length
  exact ⟨old.frame (fun x hx => frame.keep x (.inr hx)),by omega⟩

private theorem after_write
    (live : Live' entry h mark (withMemory entry h P) (n+1) (k+1) st s)
    (stable : Stable P A) (frame : FailureFrame A n k s t)
    (run : Steps image t j j u) (pc : u.pc = 0x1450) (stack : u.getReg .x2 = 0x18d0)
    (both : Both ((p,f)::st.1) u) (mem : ∀ x, ¬ Region x → u.getMem x = t.getMem x) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    FixedSegment image h (after' entry h mark (withMemory entry h P) n k (.retry next))
      t 0 (j + retryBound n k) := by
  have l := live.1
  have old : Live' entry h mark (savedHistory entry h) (n+1) (k+1) st s :=
    ⟨⟨l.fuel,l.slot,l.paid,l.length,l.tape,l.ready,l.target,l.tables.1⟩,live.2⟩
  have paid : (u.getMem 0x18d8).toNat + k = 26 := by
    rw [mem _ (Region.outside_of_bounds _ (by decide))]
    exact frame.paid
  have ix : 0 < k → u.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n) := by
    rw [mem _ (Region.outside_of_bounds _ (by decide))]
    exact frame.index
  refine .steps run (old.retryJoinWith pc stack paid ix
    (fun x hx => (mem x (retry_word hx)).trans (frame.keep x (.inl hx)))
    both.bitmap both.log ?_)
  intro hk hn m history eq
  refine ⟨history,stable.keep _ _ l.tables.2 ?_⟩
  intro x hx
  have b := stable.bounds x.val hx
  unfold Retained at b
  rw [eq _ (.inr (by omega)),mem _ (Region.outside_of_bounds _ (by omega))]
  exact frame.extra hk hn x.val hx

/-- Any of the four failure handlers. A continuing retry keeps the
same memory invariant as the scan that supplied the failed visit. -/
theorem Live'.failed_memory
    (live : Live' entry h mark (withMemory entry h P) (n+1) (k+1) st s)
    (stable : Stable P A) (site : FailureAt' t p f) (frame : FailureFrame A n k s t) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    FixedSegment image h (after' entry h mark (withMemory entry h P) n k (.retry next))
      t 0 (13 + retryBound n k) := by
  obtain ⟨ok,room⟩ := before_write live frame
  obtain ⟨j,b,u,steps,pc,sp,both,mem⟩ := write site frame.stack ok room
  exact (after_write live stable frame steps pc sp both mem).weaken le_rfl
    (Nat.add_le_add_right b _)

/-- All six status-four sites, including the nine dispatch steps. -/
theorem Live'.refused_memory
    (live : Live' entry h mark (withMemory entry h P) (n+1) (k+1) st s)
    (stable : Stable P A) (r : Row) (pc : t.pc = r.stop) (four : t.getReg .x10 = 4)
    (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller)
    (saved : SavedFor t p (failedStage r)) (frame : FailureFrame A n k s t) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,failedStage r)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    FixedSegment image h (after' entry h mark (withMemory entry h P) n k (.retry next))
      t 0 (9 + r.extra + retryBound n k) := by
  obtain ⟨ok,room⟩ := before_write live frame
  obtain ⟨u,steps,pc',sp,_,_,both,mem⟩ :=
    write_refusal r pc four base link frame.stack saved ok room
  exact after_write live stable frame steps pc' sp both mem

/-- Keep the original tree witness across the whole retry. -/
theorem Live'.failed_saved {tree : MachineState}
    (live : Live' entry h mark (withMemory entry h (SavedPath.projection tree))
      (n+1) (k+1) st s)
    (site : FailureAt' t p f) (frame : FailureFrame SavedPath.region n k s t) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    FixedSegment image h
      (after' entry h mark (withMemory entry h (SavedPath.projection tree)) n k (.retry next))
      t 0 (13 + retryBound n k) :=
  live.failed_memory (SavedPath.stable tree) site frame

/-- In particular the menu, both count tables and the chosen HT3
heap can still be used at the next paid visit. -/
theorem Live'.failed_visit_data
    (live : Live' entry h mark (VisitData.inv entry h mark) (n+1) (k+1) st s)
    (site : FailureAt' t p f) (frame : FailureFrame VisitData.region n k s t) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    FixedSegment image h (after' entry h mark (VisitData.inv entry h mark) n k (.retry next))
      t 0 (13 + retryBound n k) :=
  live.failed_memory (VisitData.supported entry mark) site frame

#print axioms Live'.failed_memory
#print axioms Live'.refused_memory
#print axioms Live'.failed_saved
#print axioms Live'.failed_visit_data
end Alias29.U2752.SignerLog.Scan
