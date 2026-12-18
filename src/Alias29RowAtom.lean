import Alias29PriceGrid
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.CDF
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
/-- One possible trajectory within the four slots, prior to the labelled rank. -/
structure Atom where
  lo : ℕ
  hi : ℕ
  visit : ℕ
  copies : ℕ
  stay : ℕ
def select (e : Atom) (i : Fin 4) := e.lo ≤ i.val ∧ i.val < e.hi
instance (e : Atom) (i : Fin 4) : Decidable (select e i) := by unfold select; infer_instance
def restrictTo (b : ℕ) (e : Atom) (t : Quad) : Quad :=
  fun i => if select e i then t i else cap b + 1
def sends (b : ℕ) (e : Atom) (z : Fin (radix b)) (t : Quad) :=
  ∀ i : Fin 4, select e i → vec b z i < t i
def visits (b : ℕ) (e : Atom) (t : Quad) :=
  ∀ i : Fin 4, e.visit = i.val → cap b + 1 ≤ t i
instance (b : ℕ) (e : Atom) (t : Quad) : Decidable (visits b e t) := by unfold visits; infer_instance
def rowAtom (b base : ℕ) (t : Quad) (e : Atom) :=
  if visits b e t then
    countAt (packed b) (restrictTo b e t) * (e.copies * base^e.stay)
  else 0

theorem countedSends (b : ℕ) (e : Atom) (t : Quad) (ht : ∀ i, t i ≤ cap b+1) :
    countAt (packed b) (restrictTo b e t) = (univ.filter fun z => sends b e z t).card := by
  rw [exactCount b _ (by intro i; unfold restrictTo; split; exact ht i; exact le_rfl),admitted]
  apply congrArg Finset.card
  apply filter_congr
  intro z _
  unfold sends
  apply forall_congr'
  intro i
  by_cases h : select e i
  · simp only [restrictTo,if_true,h,true_implies,vec]
  · simp only [restrictTo,if_false,h,false_implies,iff_true]
    exact Nat.lt_succ_of_le (bounded b z _)
theorem expand (b base : ℕ) (e : Atom) (t : Quad) (ht : ∀ i, t i ≤ cap b+1) :
    rowAtom b base t e =
    ∑ z : Fin (radix b), if visits b e t ∧ sends b e z t then e.copies * base^e.stay else 0 := by
  unfold rowAtom
  rw [countedSends b e t ht]
  by_cases h : visits b e t
  · simp only [h,if_true,true_and,← sum_filter,sum_const,smul_eq_mul]
  · simp [h]
#print axioms expand
end Short2755.Primary.RootGame.Alias29.Paths
