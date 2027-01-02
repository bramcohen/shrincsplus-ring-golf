import SignLogCapFailure2752
import SignLogCapInstalled2752
import SignVisitData

/-! Preserve a memory projection across the capped signer's failure handlers
and retry. Both exhausted paths run through the stop at 0x136c. -/
namespace Alias29.U2752.LogCap.ScanAt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.Contest
open Uniform2752
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open Signer.Scan (Projection Stable Retained Chosen allCounts)
open SignerLog (image)
open SignerLog.Scan (Both FailureAt' SavedFor failedStage write write_refusal)
open SignerLog.Refusal (Row Region)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry tree s t u : MachineState} {h : Hash} {mark : Mark}
  {i j k : ℕ} {fs : History Place} {tape : Fin (2^25) → BitVec 256}
  {p : Place} {f : Stage} {P : Projection} {A : Word → Prop}

/-- The counters here are the advanced counters at the failure cut.
Only a continuing retry needs preserved data or valid count tables. -/
structure MemoryFrame (A : Word → Prop) (i j : ℕ) (s t : MachineState) : Prop where
  stack : t.getReg .x2 = 0x18d0
  paid : (t.getMem 0x18d8).toNat = j
  index : j < 15 → t.getMem 0x18d0 = BitVec.ofNat 64 i
  history : ∀ x, Region x → t.getMem x = s.getMem x
  counts : Active i j → allCounts (Signer.Scan.Bitmap.mem t)
  keep : Active i j → ∀ x, SavedWord x ∨ A x → t.getMem x = s.getMem x

def recordAnswer (entry : MachineState) (h : Hash) (i : ℕ) (tape : Fin (2^25) → BitVec 256) :=
  Function.update tape (Refresh.pos (2^25) (2^25 - (i+1))) (h (SaltWire.index entry h i))

/-- A continuing scan carries the exact failure history, salt tape prefix
and the caller's projection in addition to the capped scan invariant. -/
def MemoryAt (entry tree : MachineState) (h : Hash) (mark : Mark) (P : Projection)
    (fs : History Place) (tape : Fin (2^25) → BitVec 256) (i j : ℕ) (s : MachineState) : Prop :=
  ScanAt entry tree h mark fs i j s ∧
    (∀ q : Fin (2^25), q.val < i → tape q = h (SaltWire.index entry h q.val)) ∧
    P (Signer.Scan.Bitmap.mem s)

private theorem record_prefix (active : Active i j)
    (prior : ∀ q : Fin (2^25), q.val < i → tape q = h (SaltWire.index entry h q.val)) :
    ∀ q : Fin (2^25), q.val < i+1 →
      recordAnswer entry h i tape q = h (SaltWire.index entry h q.val) := by
  have hi := active.2
  have pos : (Refresh.pos (2^25) (2^25 - (i+1))).val = i := by
    change 2^25 - (2^25 - (i+1) + 1) = i
    omega
  intro q hq
  unfold recordAnswer
  by_cases same : q = Refresh.pos (2^25) (2^25 - (i+1))
  · rw [same,Function.update_self,pos]
  · rw [Function.update_of_ne same]
    have ne : q.val ≠ i := fun eq => same (Fin.ext (eq.trans pos.symm))
    exact prior q (by omega)

/-- The last paid slot stops before the index load. Otherwise the
restored guard either terminates or enters the next scan. -/
def memoryBound (i j : ℕ) :=
  if j < 15 then (if i + 2^21*j < 2^25 then 37 else 40) else 6

private theorem finish {post : MachineState → Prop} (pc : s.pc = 0x136c) :
    FixedSegment image h post s 0 3 :=
  (reject installed.exit h s pc).bind (b' := 0) (o' := 0) (fun _ no => no.elim)

private theorem retry_join {post : MachineState → Prop}
    (pc : s.pc = 0x1450) (stack : s.getReg .x2 = 0x18d0) (hi : i ≤ 2^25)
    (paid : (s.getMem 0x18d8).toNat = j)
    (ix : j < 15 → s.getMem 0x18d0 = BitVec.ofNat 64 i)
    (ready : Active i j → post (reenter s)) :
    FixedSegment image h post s 0 (memoryBound i j) := by
  unfold memoryBound
  by_cases more : j < 15
  · rw [if_pos more]
    have first := slot_more installed.slots pc stack (by rw [paid]; exact more)
    have run := first.trans (resume_steps installed rfl stack hi more (ix more) paid)
    by_cases room : i + 2^21*j < 2^25
    · have live : Active i j := ⟨more,room⟩
      rw [guardPC,if_pos live] at run
      rw [if_pos room]
      exact .steps run (.next (ready live))
    · have off : ¬ Active i j := fun a => room a.2
      rw [guardPC,if_neg off] at run
      rw [if_neg room]
      exact .steps run (finish rfl)
  · rw [if_neg more]
    have stop : (retryTarget s).pc = 0x136c := if_neg (by omega)
    exact .steps (slot_steps installed.slots pc stack) (finish stop)

private theorem before_write (live : ScanAt entry tree h mark fs i j s)
    (frame : MemoryFrame A (i+1) (j+1) s t) : Both fs t ∧ fs.length < 26 := by
  have := live.live.1
  exact ⟨live.both.frame frame.history,by rw [live.length]; omega⟩

private theorem memory_after_write (live : ScanAt entry tree h mark fs i j s)
    (prior : ∀ q : Fin (2^25), q.val < i → tape q = h (SaltWire.index entry h q.val))
    (old : P (Signer.Scan.Bitmap.mem s)) (stable : Stable P A)
    (frame : MemoryFrame A (i+1) (j+1) s t)
    (run : Steps image t k k u) (pc : u.pc = 0x1450) (stack : u.getReg .x2 = 0x18d0)
    (both : Both ((p,f)::fs) u) (mem : ∀ x, ¬ Region x → u.getMem x = t.getMem x) :
    FixedSegment image h (MemoryAt entry tree h mark P ((p,f)::fs)
      (recordAnswer entry h i tape) (i+1) (j+1)) t 0 (k + memoryBound (i+1) (j+1)) := by
  have paid : (u.getMem 0x18d8).toNat = j+1 := by
    rw [mem _ (fun r => absurd (history_band r) (by decide)),frame.paid]
  have ix : j+1 < 15 → u.getMem 0x18d0 = BitVec.ofNat 64 (i+1) :=
    fun more => (mem _ (fun r => absurd (history_band r) (by decide))).trans (frame.index more)
  refine .steps run (retry_join pc stack (by have := live.live.2; omega) paid ix ?_)
  intro active
  have data : Carry entry tree h mark t :=
    live.carry.of_counts (frame.counts active) fun x hx => frame.keep active x (.inl hx)
  have moved : Carry entry tree h mark u := data.transfer fun x hx => mem x hx.safe
  refine ⟨restored_scan stack (ix active.1) paid active (Nat.succ_le_succ live.order)
    (congrArg Nat.succ live.length) both moved,record_prefix live.live prior,stable.keep _ _ old ?_⟩
  intro x hx
  have bounds := stable.bounds x.val hx
  unfold Retained at bounds
  have safe : ¬ Region x.val := fun r => by have := history_band r; omega
  exact (reenter_mem u x.val (by omega)).trans
    ((mem x.val safe).trans (frame.keep active x.val (.inr hx)))

/-- Any of the four handlers, including the retry or the final rejection. -/
theorem failed_memory (live : ScanAt entry tree h mark fs i j s)
    (prior : ∀ q : Fin (2^25), q.val < i → tape q = h (SaltWire.index entry h q.val))
    (old : P (Signer.Scan.Bitmap.mem s)) (stable : Stable P A)
    (site : FailureAt' t p f) (frame : MemoryFrame A (i+1) (j+1) s t) :
    FixedSegment image h (MemoryAt entry tree h mark P ((p,f)::fs)
      (recordAnswer entry h i tape) (i+1) (j+1)) t 0 (13 + memoryBound (i+1) (j+1)) := by
  obtain ⟨ok,room⟩ := before_write live frame
  obtain ⟨k,b,u,steps,pc,sp,both,mem⟩ := write site frame.stack ok room
  exact (memory_after_write live prior old stable frame steps pc sp both mem).weaken le_rfl
    (Nat.add_le_add_right b _)

/-- All six status-four sites, including the nine dispatch steps. -/
theorem refused_memory (live : ScanAt entry tree h mark fs i j s)
    (prior : ∀ q : Fin (2^25), q.val < i → tape q = h (SaltWire.index entry h q.val))
    (old : P (Signer.Scan.Bitmap.mem s)) (stable : Stable P A)
    (r : Row) (pc : t.pc = r.stop) (four : t.getReg .x10 = 4)
    (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller)
    (saved : SavedFor t p (failedStage r)) (frame : MemoryFrame A (i+1) (j+1) s t) :
    FixedSegment image h (MemoryAt entry tree h mark P ((p,failedStage r)::fs)
      (recordAnswer entry h i tape) (i+1) (j+1)) t 0 (9 + r.extra + memoryBound (i+1) (j+1)) := by
  obtain ⟨ok,room⟩ := before_write live frame
  obtain ⟨u,steps,pc',sp,_,_,both,mem⟩ :=
    write_refusal r pc four base link frame.stack saved ok room
  exact memory_after_write live prior old stable frame steps pc' sp both mem

/-- Keep the original tree witness across the whole retry. -/
theorem failed_saved (live : ScanAt entry tree h mark fs i j s)
    (prior : ∀ q : Fin (2^25), q.val < i → tape q = h (SaltWire.index entry h q.val))
    (site : FailureAt' t p f) (frame : MemoryFrame Signer.Scan.SavedPath.region (i+1) (j+1) s t) :
    FixedSegment image h (MemoryAt entry tree h mark (Signer.Scan.SavedPath.projection tree) ((p,f)::fs)
      (recordAnswer entry h i tape) (i+1) (j+1)) t 0 (13 + memoryBound (i+1) (j+1)) :=
  live.failed_memory prior (Signer.Scan.SavedPath.projected.mpr live.carry.path)
    (Signer.Scan.SavedPath.stable tree) site frame

/-- Keep the chosen HT3 tree, count tables and menu. The count tables
may have been refreshed on the paid visit. -/
theorem failed_visit_data (live : ScanAt entry tree h mark fs i j s)
    (prior : ∀ q : Fin (2^25), q.val < i → tape q = h (SaltWire.index entry h q.val))
    (choice : Chosen entry mark tree)
    (site : FailureAt' t p f) (frame : MemoryFrame Signer.Scan.SavedPath.region (i+1) (j+1) s t) :
    FixedSegment image h (MemoryAt entry tree h mark (Signer.Scan.VisitData.memory entry mark) ((p,f)::fs)
      (recordAnswer entry h i tape) (i+1) (j+1)) t 0 (13 + memoryBound (i+1) (j+1)) := by
  refine (live.failed_saved prior site frame).bind (b' := 0) (o' := 0) ?_
  rintro v ⟨next,answers,path⟩
  exact .next ⟨next,answers,⟨⟨tree,choice,path⟩,next.carry.counts⟩,
    Signer.Scan.Stores.Menu.payload_iff.mpr next.carry.high⟩

#print axioms failed_memory
#print axioms refused_memory
#print axioms failed_saved
#print axioms failed_visit_data
end Alias29.U2752.LogCap.ScanAt
