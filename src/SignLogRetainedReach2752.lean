import SignLogRetainedInsert2752
import SignLogHeapLinksStep2752

/-! See SignLogRetainedArchive2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
variable {l : Layer} {I : Inputs} {H G K : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {j k li ri : ℕ} {c : Config}

theorem stepArchive (real : RealS l I Offer Inv c s)
    (old : Archive l I h c.H) (wait : Pending c) :
    Archive l I h (succ l I h c).H ∧ Pending (succ l I h c) := by
  obtain ⟨H,ph,L⟩ := c
  have pr := real.1.1
  change Archive l I h H at old
  cases ph with
  | seek =>
    rw [succ_seek]
    unfold seekNext
    split <;> exact ⟨old,trivial⟩
  | tip =>
    have a := TipAt.of_case pr.1 pr.2.1 pr.2.2
    exact ⟨old.tip a _,trivial⟩
  | row =>
    rw [succ_row]
    split
    · exact old.row _
    · exact old.root
  | matched li ri =>
    have a : MatchAt l I H s li ri := pr
    rw [succ_matched]
    unfold matchedNext
    split
    · exact ⟨old.matchWrite a wait _,trivial⟩
    · split
      · exact ⟨old.appendWrite a wait,trivial⟩
      · exact ⟨old,trivial⟩
  | resume n =>
    have back : Archive l I h H.popped := old
    rw [succ]
    split
    · exact back.row _
    · exact back.root
  | stopped => exact ⟨old,trivial⟩

theorem archiveReach (B : Books l Inv) (offer : ∀ H t, RootHit l I H t → Offer H t)
    (real : RealS l I Offer Inv c s) (old : Archive l I h c.H) (wait : Pending c) {n : ℕ}
    (live : ∀ i < n, ((succ l I h)^[i] c).phase ≠ .stopped) :
    ∀ i ≤ n, Archive l I h ((succ l I h)^[i] c).H ∧ Pending ((succ l I h)^[i] c) := by
  intro i hi
  exact ((detPhases (I := I) (h := h) B offer).reach
    (fun c => Archive l I h c.H ∧ Pending c)
    (fun _ _ r _ q => stepArchive r q.1 q.2) real ⟨old,wait⟩ live i hi).1

theorem Archive.search (old : Archive l I h H) (at0 : AtSeek l I H s)
    (sh : Shape l H none) {n : ℕ}
    (live : ∀ i < n, ((succ l I h)^[i] ⟨H,.seek,L⟩).phase ≠ .stopped) :
    Archive l I h ((succ l I h)^[n] ⟨H,.seek,L⟩).H := by
  have r : RealS l I (RootHit l I) (fun _ _ => True) ⟨H,.seek,L⟩ s :=
    ⟨⟨at0,trivial,sh⟩,fun e => by cases e⟩
  exact (archiveReach (books_true l) (fun _ _ x => x) r old trivial live n le_rfl).1

theorem zeroArchive : Archive l I h H₀ := Archive.empty (fun _ => rfl)

#print axioms stepArchive
#print axioms archiveReach
#print axioms Archive.search
#print axioms zeroArchive
end Alias29.U2752.LogHeap.Logical.Traverse
end
