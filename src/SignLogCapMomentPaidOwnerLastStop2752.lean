import SignLogCapMomentPaidOwnerTrace2752
import SignLogCapMomentPaidHTPassPadding2752
import SignLogCapOwnerRetry2752

/-! The last-level Owner handler and selected-state padding.
See docs/reduction/SharedPaidOwnerLastStop2752.md. -/

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open Alias29.Contest.SaltWire (message)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open SignerLog.Scan (LowerFrame SavedFor)
open SignerLog.Scan.TargetStages (issued)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed)
open SignerLog.Scan.TargetStages.Retry.A5 (packed)
open Signer.Scan.Attached.Route (Ring Counter)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2752.Asked (calls calls_pure)
open Price (TimedCalls)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

/-- At the last level the Owner failure writer exhausts the paid count. -/
theorem owner_failure_handler_to_reject {entry tree old decoded s t : MachineState}
    {h : Hash} {mark : Mark} {fs : History Place} {i : ℕ} {p : Place}
    (scan : ScanAt entry tree h mark fs i 14 old)
    (ring : Ring extra old decoded p (2^25-(i+1)) (26-(14+1)) s) (tab : HasCounts s)
    (pc : t.pc = 0x8ce8) (base : t.getReg .x2 = 0x18d0) (frame : LowerFrame s t) :
    ∃ v n c, Steps image t n c v ∧ v.pc = 0x136c := by
  have returnFrame := OwnerStart.from_ring scan ring tab
  have pos : SavedFor t p .owner := by
    change (t.getMem 4320).toNat = SignerLog.Keys.pos p
    rw [frame.route.index_word]
    exact returnFrame.pos
  have history : SignerLog.Scan.Both fs t := by
    apply returnFrame.both.frame
    intro q atWord
    rcases atWord with first | second | ⟨k,room,rfl⟩
    · exact frame.route.retry q (.inr (.inl first))
    · exact frame.route.retry q (.inr (.inr second))
    · exact frame.log k room
  obtain ⟨_,_,w,write,atSlot,stack,_,keep⟩ := SignerLog.Scan.write
    (f := .owner) (p := p) ⟨pc,pos⟩ base history (by rw [returnFrame.len]; decide)
  have paid : (w.getMem 0x18d8).toNat = 15 := by
    rw [keep _ (fun bad => absurd (history_band bad) (by decide)),
      frame.route.counter _ (by unfold Counter; decide)]
    exact returnFrame.paid
  have rejectPC : (retryTarget w).pc = 0x136c := by
    change (if (w.getMem 0x18d8).toNat < 15 then 0x145c else 0x136c) = _
    rw [paid] <;> rfl
  exact ⟨_,_,_,write.trans (slot_steps installed.slots atSlot stack),rejectPC⟩

/-- A selected terminal runs only ordinary instructions up to its successful halt. -/
theorem owner_typed_padding {s : MachineState} (typed : Typed s) (h : Hash) :
    ∃ fuel ≥ 13, calls h (execute image fuel s) = [] := by
  obtain ⟨t,n,path,dry,_,yes,_⟩ := packed h s typed
  have terminal : calls h (execute image 13 t) = [] := by
    unfold issued at yes
    split at yes
    next op =>
      obtain ⟨mode,code⟩ := of_decide_eq_true yes
      rw [show 13 = 12+1 by decide, execute_halt 12 op mode, if_pos code, calls_pure]
    · contradiction
  obtain ⟨k,_,requests⟩ := TimedCalls.of_stopped path dry
  refine ⟨13+k,by omega,?_⟩
  rw [requests 13, List.nil_append, terminal]

/-- A physical Owner trace gives a last-level candidate with every intervening
unchanged-level Ready excluded. -/
theorem last_owner_ring_stop_window {D : Finset Query} (sk : SecretKey)
    (tree : Price.Sample D → MachineState) (mark : Price.Sample D → Mark) {x : Price.Sample D}
    {a i : ℕ} {p : Place} {fs : History Place} {old decoded t : MachineState} {qs : List Query}
    (live : Price.runOpen sub sk x a)
    (scan : ScanAt (Price.entryOf sub sk x) (tree x) (Price.hashOf x) (mark x) fs i 14 old)
    (ring : Ring extra old decoded p (2^25-(i+1)) (26-(14+1)) (Price.runState sub sk x a))
    (tables : HasCounts (Price.runState sub sk x a))
    (trace : TimedCalls (Price.hashOf x) image (Price.runState sub sk x a) t qs)
    (off : ∀ q ∈ qs, q ∉ Set.range (message (Price.entryOf sub sk x)))
    (result : Typed t ∨ (t.pc = 0x8ce8 ∧ t.getReg .x2 = 0x18d0 ∧
      LowerFrame (Price.runState sub sk x a) t)) :
    ∃ b, a ≤ b ∧ Price.runOpen sub sk x b ∧
      (Typed (Price.runState sub sk x b) ∨ (Price.runState sub sk x b).pc = 0x136c) ∧
      ∀ r, a ≤ r → r ≤ b → ¬ Price.readyOf sub sk tree mark x (i+1) 14 (Price.runState sub sk x r) := by
  rcases result with typed | ⟨pc,stack,frame⟩
  · obtain ⟨k,minimum,empty⟩ := owner_typed_padding typed (Price.hashOf x)
    have padding : ∃ k ≥ 13, ∀ q ∈ calls (Price.hashOf x) (execute image k t),
        q ∉ Set.range (message (Price.entryOf sub sk x)) := by
      refine ⟨k,minimum,?_⟩
      intro q seen
      rw [empty] at seen
      cases seen
    obtain ⟨b,ab,liveB,stateB,quiet⟩ := no_ready_through_overlapping_handoff sk tree mark live trace off padding
    refine ⟨b,ab,liveB,.inl (by rw [stateB]; exact typed),fun r ar rb => ?_⟩
    exact quiet r (i+1) 14 (by omega) rb
  · obtain ⟨v,_,_,steps,rejectPC⟩ := owner_failure_handler_to_reject scan ring tables pc stack frame
    have path : TimedCalls (Price.hashOf x) image (Price.runState sub sk x a) v qs := by
      simpa only [List.append_nil] using trace.trans (TimedCalls.of_steps steps)
    obtain ⟨k,endLive,endState,_⟩ := Price.timed_calls_after sk x live path
    exact ⟨a+k,Nat.le_add_right _ _,endLive,.inr (by rw [endState]; exact rejectPC),
      fun _ ar _ => no_ready_after_paid_reject_any sk tree mark live ar rejectPC path off⟩

#print axioms owner_failure_handler_to_reject
#print axioms owner_typed_padding
#print axioms last_owner_ring_stop_window

end Alias29.U2752.LogCap
