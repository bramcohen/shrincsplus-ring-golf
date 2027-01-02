import Uniform2752InteriorJointIntervalMean

/-! JointWordOwners2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch Law Sites
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {k : Fin 3} {q : ℕ} (I : Finset (Fin q)) (R : Core k)
variable {J : Type} [Fintype J] (D : Intervals J (Fin q) 45)
  (W : ∀ i, Fin (Event.width k) → Bits (D.len i) → Prop)

def ownerWord (x : GuardData k q) (i : J) (z : Bits (D.len i)) : ℚ :=
  if W i (x.1 (D.label i)).1 z then 1 else 0

def wordFactor (l : Fin q) (v : Fin (Event.width k)) : ℚ :=
  ∏ i ∈ univ.filter (fun i => D.label i = l),
    avg (fun z => if W i v z then (1:ℚ) else 0)

def ownerHit (l : Fin q) (v : Fin (Event.width k)) : ℚ :=
  if (v = R.1 ↔ l ∈ I) then 1 else 0

def wordBase (a : ℚ) (x : GuardData k q) :=
  (∏ l, ownerHit I R l (x.1 l).1) * coreTest R a (splitOwners k q x).2

theorem labelProduct (x : GuardData k q) :
    (∏ i, avg (ownerWord D W (visible (readsLast D) x) i)) =
    ∏ l, wordFactor D W l (x.1 l).1 := by
  rw [← prod_fiberwise_of_maps_to (fun i _ => mem_univ (D.label i))]
  refine prod_congr rfl fun l _ => prod_congr rfl fun i hi => ?_
  change avg (fun z => if W i (x.1 (D.label i)).1 z then (1:ℚ) else 0) = _
  rw [(mem_filter.mp hi).2]

theorem hitPrice (l : Fin q) (v : Fin (Event.width k)) :
    wordFactor D W l v * ownerHit I R l v =
      ownerTest I R (wordFactor D W) l v * (if l ∈ I then wordFactor D W l R.1 else 1) := by
  by_cases inside : l ∈ I <;> by_cases eq : v = R.1 <;>
    simp [ownerHit,ownerTest,inside,eq]

def wordConstant (a : ℚ) := a * ∏ l ∈ I, wordFactor D W l R.1

theorem wordsPaid (a : ℚ) (x : GuardData k q) :
    afterWords D (ownerWord D W) (wordBase I R a) x =
      (∏ l, ownerTest I R (wordFactor D W) l (x.1 l).1) *
        coreTest R (wordConstant I R D W a) (splitOwners k q x).2 := by
  unfold afterWords
  rw [labelProduct]
  change _ * ((∏ l, ownerHit I R l (x.1 l).1) * (if x.2.1 = R then a else 0)) = _
  rw [← mul_assoc,← prod_mul_distrib]
  simp_rw [hitPrice]
  rw [prod_mul_distrib,← prod_filter,show univ.filter (fun l => l ∈ I) = I by ext; simp]
  unfold coreTest wordConstant
  change _ = _ * (if x.2.1 = R then _ else _)
  split <;> ring

#print axioms labelProduct
#print axioms hitPrice
#print axioms wordsPaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
