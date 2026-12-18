import Alias29ContactsPairTab
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

structure Window where
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  tx : ℕ
  ty : ℕ
  tz : ℕ
deriving DecidableEq, Repr

variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
  {g : H → Status} {r : H → Choice}

def atAge (b : ℕ) (g : H → Status) (a : ℕ) := univ.filter fun j => ageAt b (g j) = a
def budget (t : ℕ) := if t=0 then 1 else if t=1 then 2 else 4
def coveredBy (b : ℕ) (g : H → Status) (a t : ℕ) :=
  ∀ j, ageAt b (g j)=a → badge (g j) ≤ budget t
def advanceWindow (w : Window) (q a i hit : ℕ) : Window :=
  let rem := min w.y (q-w.x-a)
  ⟨i,min 4 (a-i),w.x,rem,hit,w.tx,if rem=0 then 0 else w.ty⟩
def within (a t : ℕ) := a≤4 ∧ t≤2 ∧ (a=0 → t=0)
structure Fits (b : ℕ) (g : H → Status) (w : Window) : Prop where
  reach : Restrict b g
  k : (atAge b g 0).card = w.k
  x : min 4 (atAge b g 1).card = w.x
  y : min 4 (atAge b g 2).card = w.y
  z : min 4 (atAge b g 3).card ≤ w.z
  tx : coveredBy b g 1 w.tx
  ty : coveredBy b g 2 w.ty
  tz : coveredBy b g 3 w.tz
  capX : within w.x w.tx
  capY : within w.y w.ty
  capZ : within w.z w.tz
  size : w.k + w.x + w.y + w.z ≤ Fintype.card H

def engaged (r : H → Choice) := univ.filter fun j => (r j).shape ≠ .dark
def stays (r : H → Choice) := (univ.filter fun j =>
  (r j).shape ≠ .dark ∧ ((r j).shape.atSlot 3).live=true).card

theorem validBand {u : ℕ} (h : weight g u b (pickBand g r) ≠ 0)
    (j : H) (e : ageAt b (g j) = 1) : (r j).shape=.dark := by
  by_contra v
  apply h
  apply prod_eq_zero (mem_univ j)
  rw [pickBand,band]
  cases y : g j with
  | centered | pending => simp [y,ageAt] at e
  | released t i rad m =>
    rw [y] at e
    change min 4 (b-t)=1 at e
    simp [Status.live,v,sideRate,Status.rate,enter,show b-t≤1 by omega]

theorem disjointOne {u : ℕ} (h : weight g u b (pickBand g r) ≠ 0) :
    Disjoint (atAge b g 1) (engaged r) := by
  apply disjoint_left.mpr
  intro j a c
  exact (mem_filter.mp c).2 (validBand h j (mem_filter.mp a).2)

theorem moveCount (h : Restrict b g)
    (l : ∀ j, (r j).shape=.dark → (g j).live=false) :
    (engaged r).card = (atAge b g 0).card + load (pickBand g r) false + load (pickBand g r) true := by
  simp only [engaged,load,atAge,card_eq_sum_ones,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [(legalAge (h.1 j)).1,pickBand,band]
  by_cases e : (r j).shape=.dark
  · simp [e,l _ e]
  by_cases f : (g j).live=true <;> by_cases y : 2≤(r j).shape.first <;> simp [e,f,y]

#print axioms disjointOne
#print axioms moveCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
