import Uniform2754ChainPrefixProofOpenDay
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
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk

namespace Arrival
variable {D : Band Tile} {g l r stop t : ℤ} {xs : List Tile}

inductive Ends (D : Band Tile) (g : ℤ) : ℤ → ℤ → List Tile → Prop
 | start : Ends D g (-1) 0 []
 | append {l r : ℤ} {z : Tile} {xs : List Tile} (prior : Ends D g l r xs)
    (h : D.reaches g r z) (e : l < D.left z) :
    Ends D g (r+g) (D.right z) (xs++[z])

theorem advance {ys : List Tile} (p : D.Trail g stop l r xs)
    (a : Ends D g l r ys) : ∃ t, Ends D g t stop (ys++xs) := by
  induction p generalizing ys with
  | done => exact ⟨_,by simpa using a⟩
  | @take l r z xs h e tail ih =>
    simpa using ih (.append a h e)

theorem nonnegative (p : Ends D g l r xs) : 0 ≤ r := by
  induction p with
  | start => exact le_rfl
  | append _ h _ ih => exact ih.trans h.2.2.le

theorem cut (p : Ends D g l r xs) (hg : 0 ≤ g) : l < r+g := by
  cases p with
  | start => omega
  | append _ h _ => have a := h.2.2;omega

def incoming (D : Band Tile) (U : Finset Tile) (g r t : ℤ) :=
  (U ×ˢ Ico (0:ℤ) r).filter fun e =>
    D.right e.1=r ∧ D.left e.1 ≤ e.2+g ∧ e.2+g<t

def bounded (D : Band Tile) (g r t : ℤ) (xs : List Tile) :=
  ∃ l, Ends D g l r xs ∧ l<t

theorem initial (h : bounded D g 0 t xs) : xs=[] := by
  obtain ⟨_,a,_⟩ := h
  generalize eq : (0:ℤ) = R at a
  cases a with
  | start => rfl
  | append prior e _ =>
    have lo := nonnegative prior
    have hi := e.2.2
    omega

theorem previous (h : bounded D g r t xs) (hr : 0 < r)
    {U : Finset Tile} (all : ∀ z, D.allowed z → z ∈ U) :
    ∃ e ∈ incoming D U g r t, ∃ ys,
      bounded D g e.2 (D.left e.1) ys ∧ xs=ys++[e.1] := by
  obtain ⟨_,a,v⟩ := h
  cases a with
  | start => omega
  | @append l r z ys prior e w =>
    exact ⟨(z,r),mem_filter.mpr ⟨mem_product.mpr ⟨all z e.1,
      mem_Ico.mpr ⟨nonnegative prior,e.2.2⟩⟩,rfl,e.2.1,v⟩,ys,⟨l,prior,w⟩,rfl⟩
#print axioms previous
end Arrival
end SheetMass
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk

namespace Arrival
variable {D : Band Tile} {g l r stop t : ℤ} {xs : List Tile}


theorem sumUnionBound {I J : Type} [DecidableEq I] [DecidableEq J] (s : Finset I)
    (T : I → Finset J) (W : J → ℚ) (nn : ∀ j, 0 ≤ W j) :
    (∑ j ∈ s.biUnion T, W j) ≤ ∑ i ∈ s, ∑ j ∈ T i, W j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [biUnion_insert,sum_insert h]
    have m : (∑ j ∈ T i ∪ s.biUnion T, W j) + (∑ j ∈ T i ∩ s.biUnion T, W j) =
        (∑ j ∈ T i, W j) + ∑ j ∈ s.biUnion T, W j := sum_union_inter
    have p := sum_nonneg (s:=(T i) ∩ s.biUnion T) (fun j _ => nn j)
    exact (le_trans (le_add_of_nonneg_right p) m.le).trans (add_le_add le_rfl ih)

variable {p : Tile → ℚ} {U : Finset Tile} {F : ℤ → ℤ → ℚ} {N : ℤ}
structure Forward (D : Band Tile) (U : Finset Tile) (g N : ℤ)
    (p : Tile → ℚ) (F : ℤ → ℤ → ℚ) : Prop where
  contains : ∀ z, D.allowed z → z ∈ U
  nn : ∀ z, 0 ≤ p z
  start : ∀ t, 1 ≤ F 0 t
  step : ∀ r t, 0 < r → r ≤ N →
    (∑ e ∈ incoming D U g r t, p e.1 * F e.2 (D.left e.1)) ≤ F r t

theorem walkPos (h : ∀ z, 0 ≤ p z) (xs : List Tile) : 0 ≤ Walk.charge p xs := by
  induction xs with
  | nil => simp [Walk.charge]
  | cons z xs ih => exact mul_nonneg (h z) ih

def appendMenu (D : Band Tile) (G : ℤ → ℤ → Finset (List Tile)) (e : Tile × ℤ) :=
  (G e.2 (D.left e.1)).image (fun ys => ys++[e.1])

theorem appendCost (nn : ∀ z, 0 ≤ p z)
    (G : ℤ → ℤ → Finset (List Tile)) (e : Tile × ℤ)
    (b : (∑ xs ∈ G e.2 (D.left e.1), Walk.charge p xs) ≤ F e.2 (D.left e.1)) :
    (∑ xs ∈ appendMenu D G e, Walk.charge p xs) ≤ p e.1 * F e.2 (D.left e.1) := by
  refine (imagePrice _ _ _ (fun a _ => walkPos nn _)).trans ?_
  simp only [Walk.charge,List.map_append,List.prod_append,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,← sum_mul]
  rw [mul_comm (p e.1)]
  exact mul_le_mul_of_nonneg_right b (nn e.1)
#print axioms appendCost
end Arrival
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
