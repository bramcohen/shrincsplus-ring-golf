import Uniform2752LargeFirstRow
import Uniform2752LargeFirstFixed
import Uniform2752InteriorBandInitialMass
import Alias29ContactsDraw

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset InteriorFold.Bands.Boundary
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Start

variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X]

def peel (e : X ≃ A × B) (q : ℕ) :
    (Fin q → X) ≃ (Fin q → A) × (Fin q → B) where
  toFun a := (fun i => (e (a i)).1,fun i => (e (a i)).2)
  invFun w i := e.symm (w.1 i,w.2 i)
  left_inv a := by funext; simp
  right_inv w := by ext <;> simp

def occupiedBy (e : X ≃ A × B) (t : A) {q : ℕ} (a : Fin q → X) :=
  centerSet t (fun i => (e (a i)).1)

theorem pieces (e : X ≃ A × B) (t : A) (q c : ℕ) (f : (Fin q → X) → ℚ)
    (zero : ∀ a, (occupiedBy e t a).card ≠ c → f a = 0) :
    avg f = avg fun x : Fin q → A =>
      if (centerSet t x).card = c then avg fun y : Fin q → B => f ((peel e q).symm (x,y))
      else 0 := by
  have right (x : Fin q → A) (y : Fin q → B) :
      occupiedBy e t ((peel e q).symm (x,y)) = centerSet t x := by
    simp [occupiedBy,peel]
  unfold avg
  rw [← Equiv.sum_comp (peel e q).symm f,Fintype.sum_prod_type,
    Fintype.card_congr (peel e q),Fintype.card_prod,Nat.cast_mul,mul_comm,← div_div,
    sum_div]
  refine congrArg (· / _) (sum_congr rfl fun x _ => ?_)
  dsimp only
  split
  · rfl
  · next h =>
    rw [sum_eq_zero,zero_div]
    exact fun y _ => zero _ (by rw [right]; exact h)

def fiber (e : X ≃ A × B) (t : A) {q : ℕ} (S : Finset (Fin q))
    (f : (Fin q → X) → ℚ) :=
  ∑ x ∈ univ.filter (fun x : Fin q → A => centerSet t x = S),
    avg (fun y : Fin q → B => f ((peel e q).symm (x,y)))

theorem expanded (e : X ≃ A × B) (t : A) (q c : ℕ) (f : (Fin q → X) → ℚ)
    (zero : ∀ a, (occupiedBy e t a).card ≠ c → f a = 0) :
    avg f = (∑ S ∈ powersetCard c univ, fiber e t S f) / ((Fintype.card A ^ q : ℕ) : ℚ) := by
  rw [pieces e t q c f zero,avg,← sum_filter,Fintype.card_fun,Fintype.card_fin]
  apply congrArg (· / _)
  have mem : ∀ x ∈ univ.filter (fun x : Fin q → A => (centerSet t x).card = c),
      centerSet t x ∈ powersetCard c univ :=
    fun x hx => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩
  rw [← sum_fiberwise_of_maps_to mem]
  refine sum_congr rfl fun S hs => ?_
  have size := (mem_powersetCard.mp hs).2
  unfold fiber
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun h => ⟨by rw [h,size],h⟩⟩

theorem subset_bound (e : X ≃ A × B) (q c : ℕ) (t : X → A) (f : (Fin q → X) → X → ℚ)
    (zero : ∀ a r, (occupiedBy e (t r) a).card ≠ c → f a r = 0)
    (K : ℚ) (cap : ∀ S : Finset (Fin q), S.card = c →
      avg (fun r => fiber e (t r) S (fun a => f a r)) ≤
        (((Fintype.card A - 1)^(q-c) : ℕ) : ℚ) * K) :
    (avg fun a => avg (f a)) ≤
      (binomial (Fintype.card A) q c : ℚ) / ((Fintype.card A ^ q : ℕ) : ℚ) * K := by
  have swap : (avg fun a => avg (f a)) = avg fun r => avg fun a => f a r := by
    unfold avg
    rw [← sum_div,← sum_div,sum_comm,div_right_comm]
  rw [swap]
  simp_rw [expanded e _ q c _ (fun a => zero a _)]
  rw [avg,← sum_div,div_right_comm,div_mul_eq_mul_div,sum_comm,sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ _S ∈ powersetCard c (univ : Finset (Fin q)),
        (((Fintype.card A - 1)^(q-c) : ℕ) : ℚ) * K :=
      sum_le_sum fun S hS => cap S (mem_powersetCard.mp hS).2
    _ = _ := by rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,
      binomial,Nat.cast_mul,mul_assoc]

end Start

namespace Start
open Contacts Paths Batch SweepMatrix PhysicalRanks
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

abbrev Remaining (k : Fin 3) := Bits 44 × Vector11 × Column × Event.Other k

def unpackTicket (k : Fin 3) : Ticket ≃ Fin (Event.width k) × Remaining k :=
  (draw k).trans (Equiv.prodAssoc _ _ _)

theorem owner_zero (k : Fin 3) (a : Bucket q) (r : Ticket) :
    (occupiedBy (unpackTicket k) (Event.owner k r) a).card = boundaryCount k a r 0 := by
  unfold boundaryCount
  apply congrArg Finset.card
  ext l
  simp only [occupiedBy,centerSet,MiddleBand.centralLabels,mem_filter,mem_univ,true_and]
  change Event.owner k (a l) = Event.owner k r ↔
    (Event.path k (a l)).site 0 = (Event.path k r).site 0
  rw [Fin.ext_iff,Fin.ext_iff]
  rfl

attribute [local irreducible] avg Finset.univ
local instance : DecidableEq Timeline := fun _ _ => Classical.propDecidable _

def fee (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket) :=
  if (prefixOK k j a r ∧ MiddleBand.atPeak k false (fourth k q) e a r) ∧ tapeRecord k a r j = t
    then selected P k j b a r else 0

theorem fee_zero (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline)
    (a : Bucket q) (r : Ticket)
    (ne : (occupiedBy (unpackTicket k) (Event.owner k r) a).card ≠ (t.state 0).1.val) :
    fee P k e j b t a r = 0 := by
  rw [owner_zero] at ne
  unfold fee
  refine if_neg fun h => ne ?_
  rw [← h.2]
  exact (Nat.mod_eq_of_lt (boundary_limit k a r h.1.2.1 0)).symm

theorem initial (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) (t : Timeline)
    (ht : admissible k q e t) (K : ℚ)
    (cap : ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
      avg (fun r => fiber (unpackTicket k) (Event.owner k r) S
        (fun a => fee P k e j b t a r)) ≤
        (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) * K) :
    fixedValue P k e j b t ≤ firstMass k q (t.state 0) * K := by
  have h := subset_bound (unpackTicket k) q (t.state 0).1.val (Event.owner k)
    (fee P k e j b t) (fee_zero P k e j b t) K (by rw [Fintype.card_fin]; exact cap)
  rw [Fintype.card_fin] at h
  simp only [firstMass,ht.1,if_true]
  exact h

end Start

#print axioms Start.subset_bound
#print axioms Start.initial
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
