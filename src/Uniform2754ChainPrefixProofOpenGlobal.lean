import Uniform2754ChainPrefixProofOpenDay
import Uniform2754ChainPrefixProofOpenFoldDay
import Uniform2754ChainPrefixProofOpenCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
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
end Arrival
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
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
end Arrival
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk

namespace Arrival
variable {D : Band Tile} {g l r stop t : ℤ} {xs : List Tile}



variable {p : Tile → ℚ} {U : Finset Tile} {F : ℤ → ℤ → ℚ} {N : ℤ}

theorem prefixes (w : Forward D U g N p F) (d : ℕ) :
    ∀ r t : ℤ, 0 ≤ r → r ≤ N → r.toNat ≤ d →
    ∃ X : Finset (List Tile), (∀ xs, bounded D g r t xs → xs ∈ X) ∧
      (∑ xs ∈ X, Walk.charge p xs) ≤ F r t := by
  have base (t : ℤ) : ∃ X : Finset (List Tile), (∀ xs, bounded D g 0 t xs → xs ∈ X) ∧
      (∑ xs ∈ X, Walk.charge p xs) ≤ F 0 t :=
    ⟨{[]},fun _ h => mem_singleton.mpr (initial h), by simpa [Walk.charge] using w.start t⟩
  induction d with
  | zero =>
    intro r t lo hi d
    rw [show r=0 by omega]
    exact base t
  | succ d ih =>
    intro r t lo hi dr
    by_cases h : r=0
    · subst r;exact base t
    choose! G sub le using ih
    let S := incoming D U g r t
    refine ⟨S.biUnion (appendMenu D G),?_,?_⟩
    · intro xs hx
      obtain ⟨e,m,ys,v,rfl⟩ := previous hx (by omega) w.contains
      have k := mem_Ico.mp (mem_product.mp (mem_filter.mp m).1).2
      exact mem_biUnion.mpr ⟨e,m,mem_image.mpr
        ⟨ys,sub e.2 _ k.1 (by omega) (by omega) _ v,rfl⟩⟩
    refine (sumUnionBound S _ _ (walkPos w.nn)).trans ?_
    refine le_trans (sum_le_sum ?_) (w.step r t (by omega) hi)
    intro e m
    have k := mem_Ico.mp (mem_product.mp (mem_filter.mp m).1).2
    exact appendCost w.nn G e (le e.2 _ k.1 (by omega) (by omega))
end Arrival
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk

namespace Arrival
variable {D : Band Tile} {g l r stop t : ℤ} {xs : List Tile}



variable {p : Tile → ℚ} {U : Finset Tile} {F : ℤ → ℤ → ℚ} {N : ℤ}


theorem sectionMenu (w : Forward D U g N p F) (hg : 0 ≤ g)
    (lo : 0 ≤ r) (hi : r ≤ N) :
    ∃ X : Finset (List Tile),
      (∀ xs, xs ∈ X ↔ (D.side r).Trail g r (-1) 0 xs) ∧
      (∑ xs ∈ X, Walk.charge p xs) ≤ F r (r+g) := by
  obtain ⟨X,hX,b⟩ := prefixes w r.toNat r (r+g) lo hi le_rfl
  let test := fun xs => (D.side r).Trail g r (-1) 0 xs
  refine ⟨X.filter test, ?_, (sum_le_sum_of_subset_of_nonneg (filter_subset _ X)
    (fun xs _ _ => walkPos w.nn xs)).trans b⟩
  intro xs
  refine ⟨fun h => (mem_filter.mp h).2,fun t => mem_filter.mpr ⟨?_,t⟩⟩
  have m := strip (D.side r) D id (fun _ => rfl) (fun _ => rfl) (fun _ h => h.1) t
  obtain ⟨a,e⟩ := advance m .start
  simp only [List.map_id,List.nil_append] at e
  exact hX xs ⟨a,e,cut e hg⟩

def productSide (g : ℕ) (F G : ℤ → ℤ → ℚ) (y : ℤ) :=
  F y (y+g-1) * G (2048-y-g) (2048-y)

theorem pairMenu {d : ℕ} (hd : 0 < d) {y : ℤ} (lo : 0 ≤ y) (hi : y+d ≤ 2048)
    {S T : Finset Tile} {A B : ℤ → ℤ → ℚ} {v : ℚ}
    (left : Forward Forest.sides S (d-1) 2047 (wholeTile d v) A)
    (right : Forward (Forest.sides.flip 2048) T d 2047 (wholeTile d v) B) (n : ℕ) :
    ∃ L, includesDay n d y L ∧
      (∑ u ∈ L, sectionWeight d v u) ≤ productSide d A B y := by
  obtain ⟨X,hx,lx⟩ := sectionMenu left (by omega) lo (by omega)
  obtain ⟨Y,hy,ly⟩ := sectionMenu right (r:=2048-y-d) (by omega) (by omega) (by omega)
  refine ⟨dayMenu y X Y,⟨?_,?_⟩,?_⟩
  · intro u hu
    obtain ⟨z,_,e⟩ := mem_biUnion.mp hu
    obtain ⟨s,_,rfl⟩ := mem_image.mp e
    rfl
  · intro a b ha hb _ s sub
    refine mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨(hx a).mpr ha,(hy b).mpr hb⟩,?_⟩
    exact mem_image.mpr ⟨s,mem_powerset.mpr sub,rfl⟩
  rw [dayCost _ _ _ _ _ (fun a ha b hb =>
    Walk.clean (by omega : 0 < (d:ℤ)) ((hx a).mp ha) ((hy b).mp hb))]
  have pos := sum_nonneg (s:=X) fun z _ => walkPos left.nn z
  unfold productSide
  rw [show y + ((d:ℤ)-1)=y+d-1 by omega] at lx
  rw [show 2048-y-(d:ℤ)+d=2048-y by omega] at ly
  exact mul_le_mul lx ly (sum_nonneg fun z _ => walkPos right.nn z) (pos.trans lx)
end Arrival
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass






open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}





open Forest Forest.Walk


variable {g : ℕ} {y : ℤ} {p : ℚ}

open Arrival
theorem forwardDays (N : ℕ) (pg : 0 < g)
    {S T : Finset Tile} {A B : ℤ → ℤ → ℚ}
    (left : Forward Forest.sides S (g-1) 2047 (wholeTile g p) A)
    (right : Forward (Forest.sides.flip 2048) T g 2047 (wholeTile g p) B) :
    ∃ L, (∀ (n : ℕ), n ≤ N → ∀ (k : Fin 3) (j : ℕ), captures k n j g (L.filter (listedBoundary n))) ∧
      (∑ u ∈ L, sectionWeight g p u) ≤ ∑ y ∈ possibleStarts g, productSide g A B y := by
  have menus (y) (h : y ∈ possibleStarts g) :
      ∃ L, includesDay N g y L ∧ (∑ u ∈ L, sectionWeight g p u) ≤ productSide g A B y := by
    obtain ⟨ly,ry⟩ := mem_Icc.mp h
    exact pairMenu pg ly (by omega) left right N
  choose! U spec le using menus
  let L := (possibleStarts g).biUnion U
  refine ⟨L,?_,?_⟩
  · intro n hn k j x b y xs ys e m reg legalLaw
    have hs : y ∈ possibleStarts g := mem_Icc.mpr ⟨e.start,by have h := e.bound;omega⟩
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,hs,?_⟩,⟨y,xs,ys,reg,rfl⟩⟩
    have w := unlabel e
    have a := (spec y hs).2 _ _ w.1 w.2 (by simp only [List.length_map];omega) (GapEdges.seen (xs++ys)) (by
      rw [← List.map_append];exact legalLaw.1)
    simpa only [Boundary.read,List.map_append,List.length_map] using a
  have dis : Set.PairwiseDisjoint (possibleStarts g : Set ℤ) U := by
    intro y my z mz ne
    exact disjoint_left.mpr fun a u v => ne (((spec y my).1 a u).symm.trans ((spec z mz).1 a v))
  unfold L
  rw [sum_biUnion dis]
  exact sum_le_sum le
theorem forwardCharge {I : Type} (s : Finset I) (V : I → ℕ → ℚ) (w charge : I → ℚ)
    (pg : 0 < g) {S T : Finset Tile} {A B : ℤ → ℤ → ℚ}
    (left : Forward Forest.sides S (g-1) 2047 (wholeTile g (1/134)) A)
    (right : Forward (Forest.sides.flip 2048) T g 2047 (wholeTile g (1/134)) B)
    {C : ℚ} (hc : 0 ≤ C)
    (env : ∀ d, gapShifted g d (fun t => ∑ i ∈ s, w i * V i t) * 134^d ≤ C)
    (bound : ∀ L : Finset Boundary, (∀ (n : ℕ), n ≤ 28 → ∀ k j,
        captures k n j g (L.filter (listedBoundary n))) →
      ∀ i ∈ s, charge i ≤ w i * ∑ u ∈ L, gapAmount g (V i) u) :
    (∑ i ∈ s, charge i) ≤ C * ∑ y ∈ possibleStarts g, productSide g A B y := by
  obtain ⟨L,hL,bill⟩ := forwardDays 28 pg left right
  exact (sum_le_sum (bound L hL)).trans (bulkSections s V w L g hc env bill)
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
