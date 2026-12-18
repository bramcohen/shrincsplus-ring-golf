import Uniform2754ChainRepairPhysicalFactorial
import Uniform2754ChainRepairPhysicalFold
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

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [Fintype I] [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid
structure Body (n : ℕ) where
  run : Fin n → Run
  mask : List (Fin 4)
  row : List (Record (Fin n))
instance : DecidableEq (Body n) := Classical.typeDecidableEq _

def body (u : Leg n) : Body n := ⟨u.run,u.mask,u.row⟩
def Body.build (Y : Body n) (p : Lanes n) : Leg n := ⟨Y.run,Y.mask,Y.row,p⟩
def Body.demo (Y : Body n) : Leg n := Y.build (fun _ => .none)
def Body.ops (Y : Body n) (g d : ℕ) := Y.demo.kinds g d
def Body.ranks (Y : Body n) (d : ℕ) := Y.demo.rankMass d * (∏ i,runPart (Y.run i))
def Body.marks (Y : Body n) (g d : ℕ) (M : Finset (Fin n)) :=
  chargeList d Y.mask Y.row * (∏ i,usedPart (Y.run i) (Y.demo.visits g d i)
    (if i∈M then .b else .none))

def Body.stat (Y : Body n) (g d : ℕ) (M : Finset (Fin n)) : Rolling.Block :=
  {summarize (Y.ops g d) (fun _ => .none) (Y.ranks d) (Y.marks g d M) with returns:=M.card}

theorem markChoice (r : Run) (D : List Visit) (p : Lane)
    (h : (view r D).agrees p) :
    usedPart r D p = usedPart r D
      (if ((view r D) ≠ .idle ∧ (p=.b ∨ p=.c ∨ p=.d)) ∧ (view r D).tags=true then .b else .none) := by
  by_cases k : r=.dark
  · subst r
    cases D with
    | nil => simp [usedPart,markPart]
    | cons u us =>
      simp only [view,if_true] at h ⊢
      split at h <;> rename_i e <;> simp only [e,if_true,if_false] <;> cases p <;>
        first | exact False.elim (absurd h (by decide)) |
          simp [usedPart,markPart,Operation.tags]
  simp [usedPart,k]

theorem markParts (o : I → Run) (Z : I → List Visit) (p : I → Lane)
    (h : ∀ i,(view (o i) (Z i)).agrees (p i)) :
    (∏ i,usedPart (o i) (Z i) (p i)) =
      ∏ i,usedPart (o i) (Z i)
        (if i∈markers (fun j => view (o j) (Z j)) p then .b else .none) := by
  apply prod_congr rfl
  intro i _
  simp only [markers,mem_filter,classifyLink]
  exact markChoice _ _ _ (h i)

theorem exactCost (u : Leg n) (g : ℕ) (stop : s+4≤36)
    (h : ∀ i,(u.kinds g s i).agrees (u.next i)) :
    let o := u.kinds g s
    let y := (body u).stat g s (markers o u.next)
    u.cost g s = y.rank*y.marker*directScale s^(taken o u.next .b+
      (taken o u.next .c+taken o u.next .d)-y.returns)*(1/3:ℚ)^(taken o u.next .d) := by
  dsimp only
  rw [Leg.cost,rowRate u.run (u.visits g s) u.next stop h]
  dsimp only [Body.stat,Body.ranks,Body.marks,rowBlock,summarize]
  rw [markParts _ _ _ h,markerCard]
  have oeq : u.kinds g s=(fun j => view (u.run j) (u.visits g s j)) := rfl
  simp only [oeq,body,Body.demo,Body.build,Leg.kinds,Leg.rankMass,Leg.visits]
  have arrange (a b c d e f : ℚ) : a * (b*c*d*e) * f = f*b*(a*c)*d*e := by ring
  exact arrange _ _ _ _ _ _

#print axioms exactCost
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

