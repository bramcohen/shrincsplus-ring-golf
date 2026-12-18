import Uniform2754ChainRepairPhysicalMotion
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
open Paired Wide.Repair.Hybrid

inductive Act where
  | idle
  | direct (R : Run) (discount : Bool)
  | ticket (u : Visit) (discount : Bool)

def Act.target (s : ℕ) (c : Account) : Act → Account
  | .idle => c
  | .direct r b => .ordinary (Credit.done s r (price c b))
  | .ticket u b => .marked u (price c b)

def Act.allowed (s : ℕ) (c : Account) : Act → Prop
  | .idle => c.hot=false
  | .direct r b => c.hot=(r.atSlot 0).central ∧ r.valid ∧ r≠.dark ∧
      (b=true → distant (s+r.first) c)
  | .ticket u b => c.hot=false ∧ u.block=s ∧
      (b=true → distant (u.date+1+u.grade) c)

def Act.real (s : ℕ) (a w : Contacts.Path) : Act → Prop
  | .idle => True
  | .direct r _ => Models a w s r
  | .ticket u _ => u.holds a w

def process : ℕ → Account → List Act → Account
  | _,c,[] => c
  | s,c,x::xs => process (s+4) (x.target s c) xs

def program : ℕ → Account → List Act → Prop
  | s,_,[] => s=36
  | s,c,x::xs => s+4≤36 ∧ x.allowed s c ∧ program (s+4) (x.target s c) xs

def reads (a w : Contacts.Path) : ℕ → List Act → Prop
  | _,[] => True
  | s,x::xs => x.real s a w ∧ reads a w (s+4) xs

variable {D : Finset Seed} {c : Account} {xs : List Act}
def ready (w : Contacts.Path) (s : ℕ) (D : Finset Seed) (c : Account) :=
  ∀ U ⊆ D,valid w s U c

theorem action {x : Act} (h : ready w s D c) (sm : s+4≤36) (e : x.allowed s c)
    (m : ∀ i∈D,x.real s (play i) w) :
    ready w (s+4) D (x.target s c) := by
  intro U sub
  cases x with
  | idle => exact stay (h U sub) e
  | direct r b =>
    rw [Act.allowed] at e
    exact run (h U sub) e.1 sm e.2.1 e.2.2.1 (fun i hi => m i (sub hi)) b e.2.2.2
  | ticket u b =>
    rw [Act.allowed] at e
    exact mark (h U sub) e.1 b e.2.1 e.2.2 (fun i hi => m i (sub hi))

theorem execute (h : ready w s D c) (plan : program s c xs)
    (m : ∀ i∈D,reads (play i) w s xs) :
    ready w 36 D (process s c xs) := by
  induction xs generalizing s c with
  | nil =>
    rw [program] at plan
    subst s
    exact h
  | cons x xs ih =>
    rw [program] at plan
    exact ih (action h plan.1 plan.2.1 (fun i hi => (m i hi).1)) plan.2.2
      (fun i hi => (m i hi).2)

#print axioms execute
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

