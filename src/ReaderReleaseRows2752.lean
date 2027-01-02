import Uniform2752DescentAssembly

/-! ReaderVerifierRelease2752, simultaneous tables and literal recovery.
The identity predicate is used before erasing it from the final tables. -/
namespace Short2755.Primary.RootGame.Alias29.Event
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Cover
open _root_.Alias29.Digest (Ticket)
set_option autoImplicit false

variable {H : Type} {k : Fin 3} {aH : H → Ticket} {τ : Ticket}

theorem steps_of_tables (A B : Nat → Nat) (lastB : B 45 = 13 + (last τ).c)
    (mate : ∀ j ≤ 45, ∀ e < cutDeg τ j,
      Mem k aH A j (Sibling (path k τ) j) (e+1))
    (own : ∀ j ≤ 45, ∀ e < B j,
      Mem k aH A j ((path k τ).site (j+1)) (e+1))
    (kids : ∀ j < 45, ∀ b,
      Mem k aH A (j+1) (step ((path k τ).site (j+1)) b) 0) :
    Nonempty (Steps k aH τ) :=
  ⟨⟨A,B,fun _ _ _ => True,lastB,fun j hj e he _ => ⟨trivial,mate j hj e he⟩,
    fun j hj e he _ => ⟨trivial,own j hj e he⟩,
    fun j hj _ b => ⟨trivial,kids j hj b⟩,trivial,trivial⟩⟩

/-- Equalities retained for binding, including the literal at a zero mate cut. -/
def Ends (S : Steps k aH τ) : Prop :=
  (∀ j ≤ 45, S.Id j (Sibling (path k τ) j) (cutDeg τ j)) ∧
  (∀ j ≤ 45, S.Id j ((path k τ).site (j+1)) (S.At j))

theorem tables_and_ends (S : Steps k aH τ) : Nonempty (Steps k aH τ) ∧ Ends S := by
  have zeros := rows_inv (path k τ) (Mem k aH S.A) S.Id S.At S.actStep S.pairStep S.start
  have m (j : Nat) (hj : j ≤ 45) := unary_run (Mem k aH S.A) S.Id j
    (Sibling (path k τ) j) (cutDeg τ j) (S.mateStep j hj) (zeros j hj).2.1
  have u (j : Nat) (hj : j ≤ 45) := unary_run (Mem k aH S.A) S.Id j
    ((path k τ).site (j+1)) (S.At j) (S.actStep j hj) (zeros j hj).1
  have lastU (j : Nat) (hj : j ≤ 45) := (u j hj _ le_rfl).1
  refine ⟨steps_of_tables S.A S.At S.hAt ?_ ?_ ?_,
    fun j hj => (m j hj _ le_rfl).1,lastU⟩
  · intro j hj e he
    exact (S.mateStep j hj e he (m j hj e he.le).1).2
  · intro j hj e he
    exact (S.actStep j hj e he (u j hj e he.le).1).2
  · intro j hj b
    exact (S.pairStep j hj (lastU j hj.le) b).2

#print axioms steps_of_tables
#print axioms tables_and_ends
end Short2755.Primary.RootGame.Alias29.Event

namespace Short2755.Primary.RootGame.Alias29.Event
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Alias29.Digest (Ticket)
open ShrincsGolf
set_option autoImplicit false

/-- Each actual read can be used for its own local implication only.
The predicate Id retains full operand equality at this row, site and degree. -/
structure PacketRows {H : Type} (k : Fin 3) (aH : H → Ticket) (τ : Ticket)
    (need read : Query → Prop) where
  A : Nat → Nat
  B : Nat → Nat
  Id : Nat → Site → Nat → Prop
  lastB : B 45 = 13 + (last τ).c
  start : Id 0 ((path k τ).site 1) 0 ∧ Id 0 (Sibling (path k τ) 0) 0
  unary : ∀ j ≤ 45, ∀ i e,
    ((i = Sibling (path k τ) j ∧ e < cutDeg τ j) ∨
      (i = (path k τ).site (j+1) ∧ e < B j)) →
    Id j i e → ∃ q, need q ∧ (read q → Id j i (e+1) ∧ Mem k aH A j i (e+1))
  pair : ∀ j < 45, Id j ((path k τ).site (j+1)) (B j) →
    ∃ q, need q ∧ (read q → ∀ b,
      Id (j+1) (step ((path k τ).site (j+1)) b) 0 ∧
      Mem k aH A (j+1) (step ((path k τ).site (j+1)) b) 0)

variable {H : Type} {k : Fin 3} {aH : H → Ticket} {τ : Ticket} {need read : Query → Prop}

def PacketRows.steps (R : PacketRows k aH τ need read) (actual : ∀ q, need q → read q) :
    Steps k aH τ where
  A := R.A
  At := R.B
  Id := R.Id
  hAt := R.lastB
  start := R.start
  mateStep := by
    intro j hj e he id
    obtain ⟨q,n,go⟩ := R.unary j hj _ e (.inl ⟨rfl,he⟩) id
    exact go (actual q n)
  actStep := by
    intro j hj e he id
    obtain ⟨q,n,go⟩ := R.unary j hj _ e (.inr ⟨rfl,he⟩) id
    exact go (actual q n)
  pairStep := by
    intro j hj id
    obtain ⟨q,n,go⟩ := R.pair j hj id
    exact go (actual q n)

#print axioms PacketRows.steps
end Short2755.Primary.RootGame.Alias29.Event

namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
open _root_.Alias29.U2754.Digest (Answer)
open ShrincsGolf

abbrev PacketsAt (P : _root_.Alias29.U2754.DigestP.Point) (xs : List Answer) (y : Answer)
    (need read : Query → Prop) :=
  Short2755.Primary.RootGame.Alias29.Event.PacketRows (Census.tier (Draw2754P.read P y).1)
    (fun i : ↥(gathered P xs (Draw2754P.read P y).1) => i.val) (Draw2754P.read P y).2 need read

end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
