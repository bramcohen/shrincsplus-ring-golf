import Uniform2754ChainRepairPhysicalPoolView
import Uniform2754ChainRepairPhysicalCalendar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid
abbrev Masks := ℕ → List (Fin 4)
abbrev Tracks (n : ℕ) := Fin n → ℕ → Run
abbrev Lanes (n : ℕ) := Fin n → Lane
abbrev Ops (n : ℕ) := Fin n → Operation
def ops (r : ℕ) (m : Masks) (X : Tracks n) (b : ℕ) (row : List (Record (Fin n))) : Ops n :=
  fun i => view (X i b) (readRow r b i (m b) row)

def earlier (u : Ops n) (p : Lanes n) (b : ℕ) : Lanes n :=
  fun i => (u i).advances (decide (b=32)) (p i)

def backward (r : ℕ) (m : Masks) (X : Tracks n) (z : Lanes n) :
    List ℕ → Atlas (Fin n) → Lanes n
  | b::bs,y::ys => earlier (ops r m X b y) (backward r m X z bs ys) b
  | _,_ => z

def compatible (r : ℕ) (m : Masks) (X : Tracks n) (z : Lanes n) :
    List ℕ → Atlas (Fin n) → Prop
  | [],[] => True
  | b::bs,y::ys =>
    (∀ i,(ops r m X b y i).agrees (backward r m X z bs ys i)) ∧ compatible r m X z bs ys
  | _,_ => False

variable {a : Fin n → Contacts.Path} {q v r : ℕ} {bs : List ℕ} {us : Atlas (Fin n)}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {z : Lanes n} {X : Tracks n}

theorem restore (dates : calendar s bs)
    (e : Wide.Repair.Hybrid.possible p r q v a w R bs us)
    (physical : ∀ i b,Models (a i) w b (X i b))
    (fin : ∀ i,(z i).honest (a i) w 36) :
    let m := Wide.Repair.missing a w R
    compatible r m X z bs us ∧ ∀ i,(backward r m X z bs us i).honest (a i) w s := by
  dsimp only
  induction bs generalizing us s with
  | nil =>
    rw [calendar] at dates
    subst s
    cases us with
    | nil => exact ⟨trivial,fin⟩
    | cons => simp [Wide.Repair.Hybrid.possible] at e
  | cons b bs ih =>
    cases us with
    | nil => simp [Wide.Repair.Hybrid.possible] at e
    | cons y ys =>
      obtain ⟨rfl,sm,tail⟩ := dates
      rw [Wide.Repair.Hybrid.possible] at e
      obtain ⟨x,h⟩ := ih tail e.2
      have link (i) := follow (viewFits (physical i b) (labels sm e.1 i)) (h i) (decide (b=32))
      exact ⟨⟨fun i => (link i).1,x⟩,fun i => (link i).2⟩
#print axioms restore
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

