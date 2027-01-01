import SignLogCapFailure2752
import SignLogCapInstalled2752

/-! The failed paid visit from its failure site through the capped retry
join (FSOwnerImage2752 §3), including both exhaustion cases. -/
namespace Alias29.U2752.LogCap.ScanAt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest
open Uniform2752
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open Signer.Scan (allCounts)
open SignerLog (image)
open SignerLog.Refusal (Region Row)
open SignerLog.Scan (Both FailureAt' SavedFor failedStage write write_refusal)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry tree s t u : MachineState} {h : Hash} {mark : Mark}
  {i j : ℕ} {fs : History Place} {p : Place} {f : Stage}
  {tape : Fin (2^25) → BitVec 256}

/-- Only the salt answers before the current scan index have been read. -/
def TapePrefix (entry : MachineState) (h : Hash) (i : ℕ) (tape : Fin (2^25) → BitVec 256) :=
  ∀ k : Fin (2^25), k.val < i → tape k = h (SaltWire.index entry h k.val)

private theorem extend (live : Active i j) (seen : TapePrefix entry h i tape) :
    TapePrefix entry h (i+1)
      (Function.update tape (Refresh.pos (2^25) (2^25 - (i+1))) (h (SaltWire.index entry h i))) := by
  let pos := Refresh.pos (2^25) (2^25 - (i+1))
  have val : pos.val = i := by
    unfold Active at live
    change 2^25 - (2^25 - (i+1) + 1) = i
    omega
  intro k hk
  change Function.update tape pos _ k = _
  by_cases same : k = pos
  · rw [same,Function.update_self,val]
  · rw [Function.update_of_ne same]
    have ne : k.val ≠ pos.val := fun e => same (Fin.ext e)
    exact seen k (by omega)

/-- Keep the exact failed history and all earlier answers on a continuing
retry. A scan at either exhausted counter is impossible by `ScanAt.live`. -/
def AfterFailure (entry tree : MachineState) (h : Hash) (mark : Mark)
    (fs : History Place) (p : Place) (f : Stage) (i j : ℕ)
    (tape : Fin (2^25) → BitVec 256) (u : MachineState) : Prop :=
  ScanAt entry tree h mark ((p,f)::fs) (i+1) (j+1) u ∧
    TapePrefix entry h (i+1)
      (Function.update tape (Refresh.pos (2^25) (2^25 - (i+1))) (h (SaltWire.index entry h i)))

private theorem exhausted {post : MachineState → Prop} (pc : u.pc = 0x136c) :
    FixedSegment image h post u 0 3 :=
  (reject installed.exit h u pc).bind (b' := 0) (o' := 0) (fun _ no => no.elim)

/-- The history write preserves the counters and carried data. The last
paid slot goes straight to rejection without using the salt index. -/
private theorem finish_write (scan : ScanAt entry tree h mark fs i j s)
    (seen : TapePrefix entry h i tape)
    (paid : (t.getMem 0x18d8).toNat = j+1)
    (ix : j+1 < 15 → t.getMem 0x18d0 = BitVec.ofNat 64 (i+1))
    (counts : allCounts (Signer.Scan.Bitmap.mem t))
    (keep : ∀ x, SavedWord x ∨ Region x → t.getMem x = s.getMem x)
    (pc : u.pc = 0x1450) (sp : u.getReg .x2 = 0x18d0)
    (updated : Both ((p,f)::fs) u) (frame : ∀ x, ¬ Region x → u.getMem x = t.getMem x) :
    FixedSegment image h (AfterFailure entry tree h mark fs p f i j tape) u 0 40 := by
  have paid' : (u.getMem 0x18d8).toNat = j+1 := by
    rw [frame _ (fun r => absurd (history_band r) (by decide)),paid]
  by_cases more : j+1 < 15
  · have ix' : u.getMem 0x18d0 = BitVec.ofNat 64 (i+1) :=
      (frame _ (fun r => absurd (history_band r) (by decide))).trans (ix more)
    have carry := scan.carry.of_counts counts (fun x hx => keep x (.inl hx))
    have data : Carry entry tree h mark u := carry.transfer (fun x hx => frame x hx.safe)
    have hi : i+1 ≤ 2^25 := by have := scan.live; unfold Active at this; omega
    have a : AfterWrite (fun _ _ => AfterFailure entry tree h mark fs p f i j tape) (i+1) (j+1) u :=
      ⟨pc,sp,hi,ix',paid',fun live =>
        ⟨restored_scan sp ix' paid' live (Nat.succ_le_succ scan.order)
          (congrArg Nat.succ scan.length) updated data,extend scan.live seen⟩⟩
    refine (a.finish installed h).bind (b' := 0) (o' := 3) ?_
    rintro v (next|⟨_,stop⟩)
    · exact (FixedSegment.next next).weaken le_rfl (by decide)
    · exact exhausted stop
  · have stop : (retryTarget u).pc = 0x136c := if_neg (by omega)
    exact (FixedSegment.steps (slot_steps installed.slots pc sp) (exhausted stop)).weaken
      le_rfl (by decide)

/-- A paid miss records its stage and either rejects or reaches the next
scan. The 15-visit cap implies room in the 26-entry physical log. -/
theorem failed (scan : ScanAt entry tree h mark fs i j s) (seen : TapePrefix entry h i tape)
    (site : FailureAt' t p f) (base : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat = j+1)
    (ix : j+1 < 15 → t.getMem 0x18d0 = BitVec.ofNat 64 (i+1))
    (counts : allCounts (Signer.Scan.Bitmap.mem t))
    (keep : ∀ x, SavedWord x ∨ Region x → t.getMem x = s.getMem x) :
    FixedSegment image h (AfterFailure entry tree h mark fs p f i j tape) t 0 53 := by
  have old : Both fs t := scan.both.frame (fun x hx => keep x (.inr hx))
  have room : fs.length < 26 := by rw [scan.length]; have := scan.live.1; omega
  obtain ⟨k,bound,u,steps,pc,sp,updated,frame⟩ := write site base old room
  have tail := finish_write scan seen paid ix counts keep pc sp updated frame
  exact (FixedSegment.steps steps tail).weaken le_rfl (by omega)

/-- A local status four follows the same failed-visit continuation at
each of the six cuts. The caller supplies the values before dispatch. -/
theorem refused (scan : ScanAt entry tree h mark fs i j s) (seen : TapePrefix entry h i tape)
    (r : Row) (pc : t.pc = r.stop) (four : t.getReg .x10 = 4)
    (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller)
    (stack : t.getReg .x2 = 0x18d0) (saved : SavedFor t p (failedStage r))
    (paid : (t.getMem 0x18d8).toNat = j+1)
    (ix : j+1 < 15 → t.getMem 0x18d0 = BitVec.ofNat 64 (i+1))
    (counts : allCounts (Signer.Scan.Bitmap.mem t))
    (keep : ∀ x, SavedWord x ∨ Region x → t.getMem x = s.getMem x) :
    FixedSegment image h (AfterFailure entry tree h mark fs p (failedStage r) i j tape)
      t 0 (9 + r.extra + 40) := by
  have old : Both fs t := scan.both.frame (fun x hx => keep x (.inr hx))
  have room : fs.length < 26 := by rw [scan.length]; have := scan.live.1; omega
  obtain ⟨u,steps,atJoin,sp,_,_,updated,frame⟩ :=
    write_refusal r pc four base link stack saved old room
  exact .steps steps (finish_write scan seen paid ix counts keep atJoin sp updated frame)

#print axioms failed
#print axioms refused
end Alias29.U2752.LogCap.ScanAt
