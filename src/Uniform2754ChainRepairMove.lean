import Uniform2754ChainRepairRoll
import Uniform2754ChainRepairInactive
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


namespace Coins
namespace Credit
variable {S : Finset Seed} {r : Run} {c : Credit}

def face : Credit → ℚ
  | fresh => 2^46
  | center M => M
  | _ => 0

theorem doneHot (s : ℕ) (r : Run) (M : ℚ) : (done s r M).hot=(r.atSlot 3).live := by
  unfold done;split
  · exact Eq.symm (by assumption)
  exact Eq.symm (Bool.eq_false_iff.mpr (by assumption))

theorem fromNone (h : S=∅) (l : r≠.dark) (v : r.valid) :
    holds w 36 S (done 32 r 0) := by
  subst S
  apply afterRun v l (by decide) (fun _ e => by contradiction)
  intro T sub _
  simp only [subset_empty] at sub
  rw [sub,card_empty,Nat.cast_zero,zero_mul,directMass,zero_div]

theorem directNext (h : holds w 32 S c) (b : c.recent)
    (k : c.hot=(r.atSlot 0).central) (l : r≠.dark)
    (v : r.valid) (m : ∀ x∈S,Models (play x) w 32 r) :
    holds w 36 S (done 32 r c.face) := by
  cases c with
  | fresh => exact fromFree v l (by decide) m
  | center _ => exact fromCenter h v l (by decide) m k.symm
  | gone d M => exact fromNone (departedEmpty b h l v m k.symm) l v
  | pin s t M =>
    change s=28 at b
    subst s
    exact fromNone (markedEmpty h l v m) l v

def move (s : ℕ) (c : Credit) (r : Run) (t : Option Wide.Ticket) :=
  if r≠.dark then done s r c.face else
    match t with
    | none => c
    | some y => pin s y (c.fee true)

theorem moveHot (g : r=.dark → c.hot=false) (s : ℕ) (t : Option Wide.Ticket) :
    (move s c r t).hot=(r.atSlot 3).live := by
  by_cases a : r=.dark
  · subst r;cases t
    · exact g rfl
    rfl
  unfold move;rw [if_pos a,doneHot]

theorem moveRecent (r : Run) (t : Option Wide.Ticket) : (move 28 fresh r t).recent := by
  unfold move done
  split
  · split
    · trivial
    exact Nat.le_add_right _ _
  cases t
  · trivial
  rfl
#print axioms directNext
#print axioms moveHot
end Credit
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

