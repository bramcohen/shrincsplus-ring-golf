import Uniform2754ChainRepairExtra
import Uniform2754ChainRepairOuterCore
import Uniform2754ChainRepairMarkPool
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


namespace Plan
variable {j : ℕ} {p : ℚ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

def surcharge (c x : ℚ) (V : ℕ → ℚ) (z : Spot) :=
  delta c d.w.width d.w.depth z * (1+x*V z.1)

def chargeAll (c o x : ℚ) (V : ℕ → ℚ) :=
  let D := slotsHere d.w.width d.w.depth
  let u := d.surcharge c x V
  Extra.base o u D * Extra.bumps o u d.aliasR D (names xs)

theorem markBound (S : Finset Spot) {x : ℚ} (hx : 0≤x) (V : ℕ → ℚ) (hv : ∀ i,0≤V i)
    (m : ℕ) :
    subsetCost S (fun z => V z.1) m * x^m ≤ ∏ z∈S,(1+x*V z.1) := by
  rw [prod_one_add,subsetCost,sum_mul]
  have h := show S.powersetCard m ⊆ S.powerset from fun _ e => mem_powerset.mpr (mem_powersetCard.mp e).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h
    (fun t _ _ => prod_nonneg (fun _ _ => mul_nonneg hx (hv _))))
  refine le_of_eq (sum_congr rfl fun t e => ?_)
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp e).2,mul_comm]

theorem lifted {c o A x : ℚ} (hc : 1≤c) (ho : 0≤o) (ha : 0≤A)
    (hx : 0≤x) (V : ℕ → ℚ) (hv : ∀ i,0≤V i) (m : ℕ)
    (budget : d.uniformBudget o A) :
    d.terms c V m * x^m ≤ d.prior * A * d.chargeAll c o x V := by
  have hd (z) : 0≤d.surcharge c x V z :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hc)) (add_nonneg zero_le_one (mul_nonneg hx (hv _)))
  have hr (i z) : 0≤d.aliasR i z := followNN .. 
  have pp : 0≤d.prior := mul_nonneg (probNN _) (probNN _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Extra.envelope ho hd hr (names xs)
    (slotsHere d.w.width d.w.depth)) (mul_nonneg pp ha))
  rw [terms,sum_mul,Extra.total,mul_sum]
  refine sum_le_sum fun S h => ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (markBound S hx V hv m) (d.importanceNN hc _)).trans ?_
  unfold importance
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (d.massBound (mem_powerset.mp h) budget) (factorNN hc _ _ _))
      (prod_nonneg fun _ _ => add_nonneg zero_le_one (mul_nonneg hx (hv _)))).trans (le_of_eq ?_)
  simp only [surcharge,prod_mul_distrib,factor]
  ring

theorem quoted {c o A x : ℚ} (hc : 1≤c) (ho : 0≤o) (ha : 0≤A)
    (V : ℕ → ℚ) (hv : ∀ i,0≤V i) (m : ℕ) (hx : 0≤x) (nz : 0<x^m)
    (budget : d.uniformBudget o A) :
    d.terms c V m ≤ d.prior * A * (d.chargeAll c o x V / x^m) := by
  rw [←mul_div_assoc,le_div_iff₀ nz]
  exact d.lifted hc ho ha hx _ hv m budget
end Plan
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


namespace Grouped
variable {j : ℕ} {I : Type} (S : Finset I) (L : I → Instance n j)
structure Shape where
  h : ℕ
  g : ℤ
  y : ℤ
  marks : List Spot

def agrees (a : Shape) :=
  ∀ i∈S, (L i).d.w.width=a.g ∧ (L i).d.w.depth=a.h ∧ (L i).start+(L i).d.w.offset=a.y ∧
     (L i).listed.map SheetMass.bare=a.marks

def budget (a : Shape) (A o : ℚ) :=
  ∀ b ≤ (slotsHere a.g a.h).card,
    (∑ i∈S,((L i).mult*(L i).d.prior)*SheetMass.freshCount (unused (L i).listed).card b)
     ≤  A*o^b

theorem grouped {a : Shape} (matchS : agrees S L a) {A o : ℚ} (u : budget S L a A o)
    (s : Finset Spot) (sub : s⊆slotsHere a.g a.h) :
    (∑ i∈S,(L i).mult*(L i).d.mass s)  ≤  A * Extra.roll o (SheetMass.slotRate a.y) a.marks s := by
  refine le_trans ?_ (SheetMass.compare (f:=fun b => ∑ i∈S,((L i).mult*(L i).d.prior)*
    SheetMass.freshCount (unused (L i).listed).card b) a.marks a.y s
    (fun j e => u j (e.trans (card_le_card sub))))
  rw [←SheetMass.gather S (fun i => SheetMass.freshCount (unused (L i).listed).card)
    (fun i => (L i).mult*(L i).d.prior)]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨g,h,y,l⟩ := matchS i hi
  rw [mul_assoc,←y,←l]
  exact mul_le_mul_of_nonneg_left ((L i).d.detailed (by rw [g,h];exact sub)) (L i).nn

def supplement (a : Shape) (c x : ℚ) (V : ℕ → ℚ) (z : Spot) :=
  delta c a.g a.h z * (1+x*V z.1)

def upper (a : Shape) (c o x : ℚ) (V : ℕ → ℚ) :=
  let D := slotsHere a.g a.h
  let u := supplement a c x V
  Extra.base o u D * Extra.bumps o u (SheetMass.slotRate a.y) D a.marks

theorem transform {a : Shape} (e : agrees S L a) {c o A x : ℚ}
    (hc : 1 ≤ c) (ho : 0 ≤ o) (ha : 0 ≤ A) (hx : 0 ≤ x) (Z : Scale) (b : ℕ)
    (nz : 0<x^b) (u : budget S L a A o) :
    inputs S L c Z b  ≤  A * (upper a c o x (read Z b) / x^b) := by
  let V := read Z b
  let cost := fun s => subsetCost s (fun z : Spot => V z.1) b
  let D := slotsHere a.g a.h
  have hv (t) : 0 ≤ V t := by
    unfold V read
    split
    · exact zero_le_one
    exact Z.nn _ _
  have non (s : Finset Spot) : 0 ≤ cost s := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hv _
  have hd (z) : 0 ≤ supplement a c x V z :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hc)) (add_nonneg zero_le_one (mul_nonneg hx (hv _)))
  have hr (i z) : 0 ≤ SheetMass.slotRate a.y i z := followNN ..
  have eq : inputs S L c Z b = ∑ s∈D.powerset,
      factor c a.g a.h s * (∑ i∈S,(L i).mult*(L i).d.mass s) * cost s := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i h => ?_
    obtain ⟨g,t,_⟩ := e i h
    rw [Plan.terms,g,t,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold Plan.importance
    rw [g,t]
    unfold cost V
    ring
  rw [←mul_div_assoc,le_div_iff₀ nz,eq,sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Extra.envelope ho hd hr a.marks D) ha)
  rw [Extra.total,mul_sum]
  refine sum_le_sum fun s h => ?_
  have m := grouped S L e u s (mem_powerset.mp h)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (Plan.markBound s hx V hv b) (mul_nonneg (factorNN hc _ _ _)
    (sum_nonneg (fun i _ => mul_nonneg (L i).nn ((L i).d.massNN _))))).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (factorNN hc _ _ _))
    (prod_nonneg fun _ _ => add_nonneg zero_le_one (mul_nonneg hx (hv _)))).trans (le_of_eq ?_)
  simp only [supplement,prod_mul_distrib,factor]
  ring
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
