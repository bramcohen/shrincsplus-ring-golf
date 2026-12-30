import LocalRecordCuts2752
import Uniform2752DescentAssembly

/-! LocalRecordRecovery2752.md. HT0 membership uses the recorded
owner search only after opening the leaf. -/
namespace Alias29.U2752.LocalRecord
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Alias29.Digest (Ticket)
set_option autoImplicit false

structure DrawTrace (Q : Type) where
  rejected : List Q
  winner : Q
  submitted : Q
  passes : Q → Prop
  earlier : ∀ q ∈ rejected, ¬ passes q

def DrawTrace.Seen {Q : Type} (t : DrawTrace Q) :=
  t.submitted ∈ t.rejected ++ [t.winner]

structure Recovery (Q : Type) where
  cuts : ℕ → Cuts
  draw : ℕ → DrawTrace Q
  root : ℕ → Prop
  fields : ℕ → Prop
  active : Prop
  key : root 4
  climb : ∀ l < 4, root (l+1) →
    ∀ c < (cuts l).p+9, (cuts l).p+6 ≤ c → (cuts l).same c 0
  readback : ∀ l < 4, root (l+1) → (cuts l).Done → (draw l).passes (draw l).submitted
  upper : ∀ l < 4, 0 < l → root (l+1) → (cuts l).Done →
    (draw l).passes (draw l).submitted → (draw l).Seen
  atZero : (cuts 0).opened → active
  owner : active → root 1 → (cuts 0).Done → (draw 0).passes (draw 0).submitted → (draw 0).Seen
  descend : ∀ l < 4, root (l+1) → (cuts l).Done →
    (draw l).submitted = (draw l).winner → root l ∧ fields l

variable {Q : Type} (R : Recovery Q)

theorem Recovery.layer (l : ℕ) (hl : l < 4) (inbound : R.root (l+1)) :
    R.root l ∧ (R.cuts l).Done ∧ R.fields l := by
  have cuts := recoverCuts (R.cuts l) (R.climb l hl inbound)
  have ok := R.readback l hl inbound cuts
  have seen : (R.draw l).Seen := by
    cases l with
    | zero => exact R.owner (R.atZero cuts.1) inbound cuts ok
    | succ n => exact R.upper _ hl (Nat.succ_pos n) inbound cuts ok
  have won := recorded _ _ _ _ (R.draw l).earlier seen ok
  have pair := R.descend l hl inbound cuts won
  exact ⟨pair.1,cuts,pair.2⟩

def StartAt (k : Fin 3) (τ : Ticket) (Id : ℕ → Site → ℕ → Prop) : Prop :=
  Id 0 ((Event.path k τ).site 1) 0 ∧ Id 0 (Sibling (Event.path k τ) 0) 0

theorem Recovery.start (k : Fin 3) (τ : Ticket) (Id : ℕ → Site → ℕ → Prop)
    (siblings : Prop) (saved : R.active → R.root 0 → StartAt k τ Id ∧ siblings) :
    R.active ∧ StartAt k τ Id ∧ siblings ∧ ∀ l < 4, (R.cuts l).Done ∧ R.fields l := by
  have a := R.layer 3 (by decide) R.key
  have b := R.layer 2 (by decide) a.1
  have c := R.layer 1 (by decide) b.1
  have d := R.layer 0 (by decide) c.1
  have live := R.atZero d.2.1
  obtain ⟨first,rest⟩ := saved live d.1
  refine ⟨live,first,rest,?_⟩
  intro l hl
  have cases4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases cases4 with rfl | rfl | rfl | rfl
  · exact d.2
  · exact c.2
  · exact b.2
  · exact a.2

#print axioms Recovery.layer
#print axioms Recovery.start
end Alias29.U2752.LocalRecord
