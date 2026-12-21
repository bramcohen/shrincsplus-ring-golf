import Uniform2754IncompleteD1TurnCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

structure WaitingPair (n : ℕ) where
  inner : Fin n
  outer : Fin n
  prior : Bool

structure TurnCase (n : ℕ) where
  kept : Finset (Fin n)
  parent : Bool
  inner : Bool
  outer : Bool

variable {n t : ℕ} {k : Fin 3} {P : Ticket → Prop} {H : Conditions n}
variable {K : Finset (Fin n)}

def turnList (S : Finset (Fin n)) (p : Option (WaitingPair n)) :=
  [false,true].flatMap fun c =>
    if p.isSome then
      [false,true].flatMap fun d => [false,true].map fun e => TurnCase.mk S c d e
    else [TurnCase.mk S c false false]

namespace TurnCase
variable (z : TurnCase n)

def lanes (p : Option (WaitingPair n)) (H : Conditions n) (K : Finset (Fin n)) (t : ℕ) :=
  let G := thinLanes H K z.kept t z.parent
  match p with
  | none => G
  | some w => pairTurns G t w.inner w.outer z.inner z.outer

def mode (p : Option (WaitingPair n)) :=
  match p with
  | none => 0
  | some w => pairMode w.prior z.parent z.inner

def fee (p : Option (WaitingPair n)) (reb : Bool) : ℚ :=
  match p with
  | none => 1
  | some w => PairPrice.charge reb w.prior z.parent z.inner z.outer

def cost (p : Option (WaitingPair n)) (P : Ticket → Prop) (H : Conditions n)
    (K : Finset (Fin n)) (price : Price) (r : Row) (t : ℕ) (f : State → ℚ)
    (s : State) (m : Marks) (a : ℕ) :=
  weight (parentTurn P t z.parent) (z.lanes p H K t) *
    (z.fee p (rebate r t s) * modeCost price r t f s m a (z.mode p))

end TurnCase

def readyPair (k : Fin 3) (t : ℕ) (H : Conditions n) (K : Finset (Fin n))
    (p : Option (WaitingPair n)) : Prop :=
  ∀ w, p = some w → w.inner ≠ w.outer ∧ Exposed k t (H w.inner) ∧
    Exposed k t (H w.outer) ∧ w.inner ∉ K ∧ w.outer ∉ K

theorem listBits (f : Bool → ℚ) :
    ([false,true].map f).sum = sumBits f := by simp [sumBits]

theorem soloList (S : Finset (Fin n)) (f : TurnCase n → ℚ) :
    ((turnList S none).map f).sum = sumBits (fun c => f ⟨S,c,false,false⟩) := by
  simp [turnList,sumBits]

theorem pairList (S : Finset (Fin n)) (w : WaitingPair n) (f : TurnCase n → ℚ) :
    ((turnList S (some w)).map f).sum =
      sumBits (fun c => sumBits fun d => sumBits fun e => f ⟨S,c,d,e⟩) := by
  simp [turnList,sumBits,add_assoc]

#print axioms pairList
#print axioms soloList
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
