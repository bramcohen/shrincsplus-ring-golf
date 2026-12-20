import Uniform2754HighSourceOrderedEventOrdTransferLoads
import Uniform2754HighSourceOrderedEventOrdTransferLocal
import Uniform2754HighSourceOrderedEventOrdTransferProjection

/-! Each direction is a permutation of sites, so a distribution of
child totals indexes exactly one plan of parent sends. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass

def childMap (b : Bool) : Equiv.Perm Site :=
  Equiv.ofBijective (fun i => step i b) (Finite.injective_iff_bijective.mp (fun _ _ => step_inj b))

local notation "A" => childMap false
local notation "B" => childMap true

def neighbour := Equiv.trans B (Equiv.symm A)

variable (R : ℕ → Slice) (P : Finset Pin) (t : ℕ)
local notation "L" => (fun i => allowed R P t i (step i false))
local notation "H" => (fun i => allowed R P t i (step i true))

def onPlan (f : TestLoad) (y : Plan Site) :=
  if enabled L H y then f (loads A B y) else 0

theorem on_left (f : TestLoad) (i : Site) (y : Plan Site) :
    onPlan R P t f (changeAt i sendLeft y) =
      onPlan R P t (oneChild R P t i (step i false) f) y := by
  have eq : loads A B (changeAt i sendLeft y) = bump (step i false) (loads A B y) :=
    funext (loads_left A B i y)
  simp only [onPlan,enabled_left,eq,oneChild]
  split_ifs <;> tauto

theorem on_right (f : TestLoad) (i : Site) (y : Plan Site) :
    onPlan R P t f (changeAt i sendRight y) =
      onPlan R P t (oneChild R P t i (step i true) f) y := by
  have eq : loads A B (changeAt i sendRight y) = bump (step i true) (loads A B y) :=
    funext (loads_right A B i y)
  simp only [onPlan,enabled_right,eq,oneChild]
  split_ifs <;> tauto

theorem on_fork (f : TestLoad) (i : Site) (r : Bool) :
    onPlan R P t (oneFork R P t i r f) = extendPlan i r (onPlan R P t f) := by
  funext y
  cases r <;>
    simp only [extendPlan,choices,Bool.false_eq_true,if_false,if_true,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,change_id,change_both,on_left,on_right]
  all_goals
    by_cases h : enabled L H y <;> simp [onPlan,h,oneFork,add_assoc]

theorem bill_eq (s : List (Site × Bool)) (f : TestLoad) :
    bill R P t s f = integrate s (onPlan R P t f) := by
  induction s generalizing f with
  | nil =>
    have h : enabled L H (fun _ => (0,0)) := by simp [enabled]
    rw [bill,integrate,onPlan,if_pos h]
    rfl
  | cons p s ih =>
    obtain ⟨i,r⟩ := p
    rw [bill,integrate,ih,on_fork]

def legalPattern (z : Pattern Site) : Prop :=
  ∀ i, (z.1 i = true → L i) ∧ (z.2 (neighbour i) = true → H i)

local instance : DecidableEq RequestRow := Classical.typeDecidableEq _

theorem routes_le_patterns (x y : RequestRow) (hs : ∀ c, (t+1,c) ∈ P ↔ c ∈ y.marks)
    (d : Site → Supply) (m : Site → ℕ) (Z : Finset (Pattern Site))
    (hd : MatchesSlots (slots (R t) x) d m)
    (hz : ∀ z, legalPattern R P t z → z ∈ Z) :
    copies (routes R P t x) y ≤
      ∑ z ∈ Z, countAt neighbour d (fun i => demand y (A i)) m z := by
  refine (routes_le_bill R P t x y hs).trans ?_
  rw [bill_eq]
  refine collect_plans _ _ _ _ _ _ _ hd ?_ ?_
  · intro p
    unfold onPlan atDemand
    split_ifs <;> omega
  intro p hp
  unfold onPlan atDemand at hp
  split_ifs at hp with he hm <;> try contradiction
  constructor
  · apply hz
    intro i
    constructor
    · exact fun h => (he i).1 (of_decide_eq_true h)
    · intro h
      apply (he i).2
      have hv := of_decide_eq_true h
      simpa [incomingPlan] using hv
  · intro i
    exact (loads_incoming A B p i).trans (congrFun hm _)

#print axioms routes_le_patterns
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
