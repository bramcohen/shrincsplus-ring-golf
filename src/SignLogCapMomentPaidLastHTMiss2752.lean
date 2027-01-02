import SignLogCapMomentPaidHTBodyTrace2752
import SignLogCapMomentPaidNoReady2752
import SignLogCapInstalled2752

/-! The exact last-level HT miss prefix through the physical rejection entry.
See docs/reduction/SharedPaidLastHTMiss2752.md. -/

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open Alias29.Contest.SaltWire (message)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open SignerLog.Refusal (Row)
open SignerLog.Scan (Both SavedFor failedStage)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (Request Report)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2752.Asked (calls)
open Price (TimedCalls)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

/-- An exhausted paid count takes the ordinary miss path straight to rejection. -/
theorem Back.last_miss_steps {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i : ℕ} {p : Place} {r : Row}
    (d : Back entry tree h mark fs i 14 p r s) (w : Windows image)
    (miss : s.getReg .x10 = 0 ∨ s.getReg .x10 = 4) :
    ∃ u n c, Steps image s n c u ∧ u.pc = 0x136c := by
  rcases miss with zero | four
  · obtain ⟨t,run,pc,sp,mem⟩ := caller_zero r s d.pc zero
    have save : SavedFor t p (failedStage r) := by
      have a := d.saved
      cases r <;> simp only [failedStage,SavedFor,mem] <;> exact a
    have point : t.pc = SignerLog.Scan.failurePC (failedStage r) :=
      pc.trans (by cases r <;> rfl)
    obtain ⟨_,_,u,write,atSlot,stack,_,keep⟩ := SignerLog.Scan.write ⟨point,save⟩
      (sp.trans d.base) (d.both.frame fun q _ => mem q) (by rw [d.len]; decide)
    have paid : (u.getMem 0x18d8).toNat = 15 := by
      rw [keep _ (fun hbad => absurd (history_band hbad) (by decide)), mem]
      exact d.paid
    have rejectPC : (retryTarget u).pc = 0x136c := by
      change (if (u.getMem 0x18d8).toNat < 15 then 0x145c else 0x136c) = _
      rw [paid] <;> rfl
    exact ⟨_,_,_,(run.trans write).trans (slot_steps w.slots atSlot stack),rejectPC⟩
  · obtain ⟨t,run,pc,_,_⟩ := caller_four r s d.pc four
    exact ⟨t,_,_,run,pc⟩

/-- A final-level miss keeps the scan-free HT body trace all the way to rejection. -/
theorem final_ht_miss_to_reject {entry tree old decoded s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i : ℕ} {p : Place} {l : Layer}
    (scan : ScanAt entry tree h mark fs i 14 old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(14+1)) l s)
    (tabs : Tables s) (lower : l = .ht0 ∨ l = .ht1) :
    ∃ (t : MachineState) (qs : List Query), Report extra p l s t ∧
      (∀ q ∈ qs, q ∉ Set.range (message entry)) ∧
      ((t.getReg .x10 = 0 ∨ t.getReg .x10 = 4) →
        ∃ u, u.pc = 0x136c ∧ TimedCalls h image s u qs) := by
  obtain ⟨t,first,rest,report,keep,_,path,_,off⟩ := ht_report_off_message req tabs h lower entry
  refine ⟨t,first ++ rest,report,off,?_⟩
  intro miss
  have back := lower_back scan req report (keep.counts tabs)
  obtain ⟨u,_,_,steps,pc⟩ := back.last_miss_steps installed miss
  exact ⟨u,pc,by simpa only [List.append_nil] using path.trans (Price.TimedCalls.of_steps steps)⟩

/-- A scan-free timed prefix to rejection excludes unfinished Ready at any later fuel. -/
theorem no_ready_after_paid_reject {D : Finset Query} (sk : SecretKey)
    (tree : Price.Sample D → MachineState) (mark : Price.Sample D → Mark) {x : Price.Sample D}
    {a r i j : ℕ} {u : MachineState} {qs : List Query}
    (oa : Price.runOpen sub sk x a) (ar : a ≤ r) (op : Price.runOpen sub sk x r)
    (pc : u.pc = 0x136c) (path : TimedCalls (Price.hashOf x) image (Price.runState sub sk x a) u qs)
    (off : ∀ q ∈ qs, q ∉ Set.range (message (Price.entryOf sub sk x))) :
    ¬ Price.readyOf sub sk tree mark x i j (Price.runState sub sk x r) := by
  obtain ⟨n,live,state,seen⟩ := Price.timed_calls_after sk x oa path
  have rejectPC : (Price.runState sub sk x (a+n)).pc = 0x136c := by
    rw [state]
    exact pc
  by_cases before : r ≤ a + n
  · refine Price.no_ready_on_paid_interval sk tree mark oa ar before (.inr rejectPC) ?_ op
    intro q mem
    rw [show a+n-a = n by omega, seen] at mem
    exact off q mem
  · intro ready
    obtain ⟨same,one⟩ := Price.ready_clock sk tree mark op ready
    have a12 := Price.runBlocks_eq_at_reject sk x live rejectPC (n := r+12) (by omega)
    have a13 := Price.runBlocks_eq_at_reject sk x live rejectPC (n := r+13) (by omega)
    omega

#print axioms Back.last_miss_steps
#print axioms final_ht_miss_to_reject
#print axioms no_ready_after_paid_reject

end Alias29.U2752.LogCap
