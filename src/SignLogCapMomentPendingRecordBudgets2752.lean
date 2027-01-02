import SignLogCapMomentNativeTreeCharge2752

/-! Retain the budget of each pending nonroot frame.
See docs/reduction/SharedPendingRecordBudgets2752.md. -/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

def pendingFrame (c : Config) : ℕ :=
  match c.phase with
  | .resume _ => c.H.active / 2
  | .stopped => 0
  | _ => c.H.active

def FrameRecordsWithin (B : ℕ → ℕ) (H : Heap) : Prop :=
  ∀ j, 2 ≤ j → (H.frame j).recs.length ≤ B j

def RecordBudget (B : ℕ → ℕ) (c : Config) : Prop :=
  FrameRecordsWithin B c.H ∧
    ∀ j, UpPath (pendingFrame c) j → 2 ≤ j → (c.H.frame j).recs.length < B j

private theorem FrameRecordsWithin.copy {B : ℕ → ℕ} {H G : Heap}
    (budget : FrameRecordsWithin B H)
    (records : ∀ j, (G.frame j).recs.length = (H.frame j).recs.length) : FrameRecordsWithin B G :=
  fun j hj => (records j).trans_le (budget j hj)

private theorem RecordBudget.shallow {B : ℕ → ℕ} {c : Config}
    (records : FrameRecordsWithin B c.H) (small : pendingFrame c ≤ 1) : RecordBudget B c := by
  refine ⟨records,?_⟩
  intro j up hj
  have := up.le
  omega

theorem record_budget_empty (B : ℕ → ℕ) : RecordBudget B ⟨H₀,.seek,L₀⟩ :=
  RecordBudget.shallow (fun _ _ => Nat.zero_le _) (by decide)

theorem record_budget_restart {B : ℕ → ℕ} {H : Heap}
    (records : FrameRecordsWithin B H) (root : H.active = 1) : RecordBudget B ⟨H,.seek,L₀⟩ :=
  RecordBudget.shallow records (by change H.active ≤ 1; omega)

private theorem RecordBudget.copy {B : ℕ → ℕ} {a b : Config} (budget : RecordBudget B a)
    (records : ∀ j, (b.H.frame j).recs.length = (a.H.frame j).recs.length)
    (pending : pendingFrame b = pendingFrame a) : RecordBudget B b := by
  refine ⟨budget.1.copy records,?_⟩
  intro j up hj
  rw [pending] at up
  exact (records j).trans_lt (budget.2 j up hj)

private theorem RecordBudget.insert_resume {B : ℕ → ℕ} {H G : Heap}
    {ph : Phase} {L M : Ledger} {n : ℕ} (budget : RecordBudget B ⟨H,ph,L⟩)
    (pending : pendingFrame ⟨H,ph,L⟩ = H.active) (active : G.active = H.active) (two : 2 ≤ H.active)
    (insert : (G.frame H.active).recs.length = (H.frame H.active).recs.length + 1)
    (others : ∀ j, j ≠ H.active → (G.frame j).recs.length = (H.frame j).recs.length) :
    RecordBudget B ⟨G,.resume n,M⟩ := by
  constructor
  · intro j hj
    by_cases here : j = H.active
    · subst j
      have self : UpPath (pendingFrame ⟨H,ph,L⟩) H.active := by
        rw [pending]
        exact UpPath.self _
      have room := budget.2 H.active self two
      rw [insert]
      omega
    · exact (others j here).trans_le (budget.1 j hj)
  · intro j up hj
    change UpPath (G.active/2) j at up
    rw [active] at up
    have before := up.le
    have earlier : UpPath (pendingFrame ⟨H,ph,L⟩) j := by
      rw [pending]
      exact up.of_parent
    exact (others j (by omega)).trans_lt (budget.2 j earlier hj)

private theorem record_budget_row_next {B : ℕ → ℕ} {a : Config} {l : Layer}
    (budget : RecordBudget B a) (H : Heap) (c : ℕ) (L : Ledger)
    (records : ∀ j, (H.frame j).recs.length = (a.H.frame j).recs.length)
    (active : H.active = pendingFrame a) : RecordBudget B (rowNext l H c L) := by
  unfold rowNext
  split
  · apply budget.copy
    · intro j
      rw [Heap.advanced,restate_recs,records]
    · change H.advanced.active = _
      exact active
  · apply budget.copy
    · intro j
      rw [Heap.cursored,restate_recs,records]
    · change H.active = _
      exact active

private theorem record_budget_root_next {B : ℕ → ℕ} {l : Layer} {H : Heap}
    (budget : FrameRecordsWithin B H) (L : Ledger) (small : H.active ≤ 1) :
    RecordBudget B (rootNext l H L) := by
  unfold rootNext
  split
  · apply RecordBudget.shallow (budget.copy (fun j => by rw [Heap.advanced,restate_recs]))
    exact small
  · exact RecordBudget.shallow (budget.copy (fun j => by rw [Heap.cursored,restate_recs])) (by decide)

/-- Only the descent branch needs fresh budget room from the demand clock. -/
theorem RecordBudget.step {B : ℕ → ℕ} {l : Layer} {I : Inputs} {h : Hash}
    {c : Config} {s : MachineState} (budget : RecordBudget B c) (live : Live l I c s)
    (room : c.phase = .seek → seekCase l c.H = .descend →
      (c.H.frame c.H.supplier).recs.length < B c.H.supplier) : RecordBudget B (succ l I h c) := by
  obtain ⟨H,ph,L⟩ := c
  cases ph with
  | seek =>
    rw [succ_seek]
    unfold seekNext
    cases dispatch : seekCase l H with
    | full => exact RecordBudget.shallow budget.1 (by decide)
    | tip => exact budget.copy (fun _ => rfl) rfl
    | row => exact budget.copy (fun _ => rfl) rfl
    | descend =>
      refine ⟨budget.1,?_⟩
      intro j up hj
      change UpPath H.supplier j at up
      unfold Heap.supplier at up
      rcases UpPath.child (Nat.mod_lt _ (by decide)) up with here | above
      · change j = H.supplier at here
        subst j
        exact room rfl dispatch
      · exact budget.2 j above hj
  | tip =>
    have tip := TipAt.of_case live.1.1.1 live.1.1.2.1 live.1.1.2.2
    have two : 2 ≤ H.active := by
      have leaf := tip.tip
      have count := count_four l
      omega
    let v := tipAnswerH l I h H
    let twin := firstTwin H.top.recs (v.extractLsb' 0 64)
      (Signer.Scan.Attached.Route.LowerCall.Tip.high l v)
    change RecordBudget B ⟨H.tipped l v twin,.resume _,_⟩
    apply budget.insert_resume rfl rfl two
    · simp only [Heap.tipped,Function.update_self]
      exact tipFrame_length l H v twin
    · intro j away
      simp only [Heap.tipped,Function.update_apply,if_neg away]
  | row =>
    rw [succ_row]
    split
    · exact record_budget_row_next budget H _ L (fun _ => rfl) rfl
    · exact record_budget_root_next budget.1 L (by omega)
  | matched li ri =>
    have atJoin : MatchAt l I H s li ri := live.1.1
    rw [succ_matched]
    unfold matchedNext
    split
    · apply budget.insert_resume rfl rfl atJoin.deep
      · simp only [Heap.matched,Function.update_self]
        exact matchedFrame_length l H _ _ _ _
      · intro j away
        simp only [Heap.matched,Function.update_apply,if_neg away]
    · split
      · apply budget.insert_resume rfl rfl atJoin.deep
        · rw [appended_frame_self,appended_len]
          rfl
        · intro j away
          rw [appended_frame_other H away]
      · exact RecordBudget.shallow budget.1 (by decide)
  | resume n =>
    rw [succ_resume]
    split
    · exact record_budget_row_next budget H.popped 0 L (fun _ => rfl) rfl
    · exact record_budget_root_next budget.1 L (by change H.active/2 ≤ 1; omega)
  | stopped => exact budget

/-- A native seek preserves its assigned record budgets up to its actual first stop. -/
theorem SeekStop.record_budget {B : ℕ → ℕ} {l : Layer} {I : Inputs} {h : Hash}
    {H : Heap} {L : Ledger} {s : MachineState} {n : ℕ} (at0 : AtSeek l I H s) (shape : Shape l H none)
    (stop : SeekStop l I h (fun _ _ => True) ⟨H,.seek,L⟩ n) (start : RecordBudget B ⟨H,.seek,L⟩)
    (room : ∀ k < n, let c := (succ l I h)^[k] ⟨H,.seek,L⟩
      c.phase = .seek → seekCase l c.H = .descend →
        (c.H.frame c.H.supplier).recs.length < B c.H.supplier) :
    RecordBudget B ((succ l I h)^[n] ⟨H,.seek,L⟩) := by
  let c : Config := ⟨H,.seek,L⟩
  let P := detPhases (I := I) (h := h) (Offer := RootHit l I) (books_true l) (fun _ _ r => r)
  have init : P.Real c s := ⟨⟨at0,trivial,shape⟩,fun no => by cases no⟩
  have bounded : ∀ k ≤ n, RecordBudget B ((succ l I h)^[k] c) := by
    intro k
    induction k with
    | zero => exact fun _ => start
    | succ k ih =>
      intro hk
      have before : k < n := by omega
      obtain ⟨t,live⟩ :=
        (P.reach (fun _ => True) (fun _ _ _ _ _ => trivial) init trivial stop.early k before.le).2
      rw [Function.iterate_succ_apply']
      exact (ih before.le).step live (room k before)
  exact bounded n le_rfl

#print axioms record_budget_empty
#print axioms record_budget_restart
#print axioms RecordBudget.step
#print axioms SeekStop.record_budget

end Alias29.U2752.LogHeap.Logical.Traverse
