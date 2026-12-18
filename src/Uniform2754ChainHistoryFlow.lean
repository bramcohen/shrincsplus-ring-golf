import Uniform2754ChainHistoryJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts Finset DeltaReturn
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

inductive Kind where
 | center | two | one | fresh | older | free
deriving DecidableEq, Repr

def ageKind (age i rad : ℕ) :=
  let z := blocks i rad
  if age < z then Kind.two else if age = z then .one else
  if age = z + 1 then .fresh else if age = z + 2 then .older else .free

def kind (b : ℕ) : Status → Kind
  | .centered => .center
  | .pending => .free
  | .released a i rad _ => ageKind (b-a) i rad

def shift : Kind → Kind
  | .two => .one
  | .one => .fresh
  | .fresh => .older
  | _ => .free

def output (r : Choice) :=
  if (r.shape.atSlot 3).live then Kind.center
  else if blocks (r.shape.finalBit-1) r.radius = 1 then .one else .two

def stepKind (c : Kind) (r : Choice) :=
  if r.shape = .dark then shift c else output r

theorem kindUpdate {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
    {S : Finset X} {M : ℚ} {g : Status} {x : X} {r : Choice}
    (old : History p key w S b M g) (hx : x ∈ S)
    (m : Choice.Matches (p x) w (4*b) r) :
    kind (b+1) (g.after b r true) = stepKind (kind b g) r := by
  rw [Status.after,stepKind]
  by_cases h : r.shape=.dark
  · rw [if_pos h,if_pos h]
    cases g with
    | centered =>
      have e := (current w b m.1).1.symm.trans (old.1 x hx)
      rw [←Choice.outset m,h] at e
      exact False.elim (Bool.false_ne_true (e.mpr rfl))
    | pending => rfl
    | released a i rad tag =>
      have := old.2.2.1
      simp only [kind,ageKind,blocks]
      split_ifs <;> first | rfl | omega
  rw [if_neg h,if_neg h,output]
  split
  · rfl
  simp only [kind,ageKind,blocks]
  split_ifs <;> first | rfl | omega

theorem restricted {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
    {S : Finset X} {M : ℚ} {g : Status} {x : X} {r : Choice}
    (old : History p key w S b M g) (og : ordinary g) (hx : x ∈ S)
    (m : Choice.Matches (p x) w (4*b) r) :
    ((kind b g = .one ∨ kind b g = .two) → r.shape = .dark) ∧
    (kind b g = .center → r.shape ≠ .dark) := by
  constructor
  · intro h
    cases g with
    | centered | pending => simp [kind] at h
    | released a i rad tag =>
      by_contra nd
      have l := Release2754.lag old hx m nd
      have hi := Run.span (Choice.valid m) nd
      have e := og.1
      simp only [kind,ageKind,blocks] at h
      split_ifs at h <;> first | contradiction | omega | simp at h
  · intro h d
    have e := (current w b m.1).1.symm.trans (old.1 x hx)
    rw [←Choice.outset m,d] at e
    cases g with
    | centered => exact Bool.false_ne_true (e.mpr rfl)
    | pending => simp [kind] at h
    | released => simp only [kind,ageKind] at h; split_ifs at h <;> contradiction

#print axioms kindUpdate
#print axioms restricted
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
