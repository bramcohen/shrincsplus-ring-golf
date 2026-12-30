import LocalRecordStart2752
import Uniform2754CallsUpper

/-! LocalRecordRecovery2752.md, Eliminating the saved-tree premise. -/
namespace Alias29.U2752.LocalRecord
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Alias29.Digest (Ticket)
open Uniform2754.Calls.Wire
set_option autoImplicit false

structure Join where
  place : Place
  channel : Channel
  left : Label
  right : Label

def Join.packet (j : Join) := upper j.place j.channel j.left j.right
def Join.side (j : Join) (b : Bool) := if b then j.right else j.left

theorem Join.sides {a b : Join} (h : a.packet = b.packet) (bit : Bool) :
    a.side bit = b.side bit := by
  obtain ⟨_,_,l,r⟩ := upper_unique h
  unfold side
  rw [l,r]

structure OwnerWalk where
  n : ℕ
  actual : ℕ → Join
  saved : ℕ → Join
  dir : ℕ → Bool
  actualRoot : Root
  savedRoot : Root
  child : ∀ i < n, (actual i).side (dir i) = (saved i).side (dir i) →
    (actual (i+1)).packet = (saved (i+1)).packet
  tip : (actual n).side (dir n) = (saved n).side (dir n) →
    actualRoot.packet = savedRoot.packet

variable (w : OwnerWalk)

def OwnerWalk.Siblings : Prop :=
  ∀ i ≤ w.n, (w.actual i).side (!(w.dir i)) = (w.saved i).side (!(w.dir i))

theorem OwnerWalk.descend (offer : (w.actual 0).packet = (w.saved 0).packet) :
    w.actualRoot = w.savedRoot ∧ w.Siblings := by
  have packets : ∀ i ≤ w.n, (w.actual i).packet = (w.saved i).packet := by
    intro i
    induction i with
    | zero => exact fun _ => offer
    | succ i ih =>
      intro hi
      exact w.child i hi (Join.sides (ih (Nat.le_of_succ_le hi)) _)
  exact ⟨Root.unique (w.tip (Join.sides (packets w.n le_rfl) _)),
    fun i hi => Join.sides (packets i hi) _⟩

def halfAt (r : Root) (b : Bool) := if b then r.y else r.x

theorem Recovery.from_owner {Q : Type} (R : Recovery Q)
    (k : Fin 3) (τ : Ticket) (Id : ℕ → Site → ℕ → Prop)
    (offer : R.active → R.root 0 → (w.actual 0).packet = (w.saved 0).packet)
    (identify : ∀ b, halfAt w.actualRoot b = halfAt w.savedRoot b →
      Id 0 (step ((Event.path k τ).site 0) b) 0) :
    R.active ∧ StartAt k τ Id ∧ w.Siblings ∧ ∀ l < 4, (R.cuts l).Done ∧ R.fields l := by
  apply R.start k τ Id w.Siblings
  intro active root
  obtain ⟨eq,siblings⟩ := w.descend (offer active root)
  have both (b : Bool) := identify b (congrArg (fun r => halfAt r b) eq)
  refine ⟨⟨?_,both (!((Event.path k τ).dir 0))⟩,siblings⟩

#print axioms Join.sides
#print axioms OwnerWalk.descend
#print axioms Recovery.from_owner
end Alias29.U2752.LocalRecord
