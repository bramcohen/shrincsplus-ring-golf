import Uniform2752LargeFirstReadRootDates
import Uniform2752LargeFirstReadRootSplit
import Uniform2752LargeSweepSubset

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X Y I M : Type} [DecidableEq I] [Fintype I] [DecidableEq X] [Fintype X]

/-- Sum a distinguished family and a product of ordinary menus. Incoming
charges are a sum over ordinary dates plus the first-root increment. -/
theorem root_price (B : Finset Y) (first : Y → Finset X) (fee : Y → ℚ)
    (D : I → Finset M) (site : I → M → Finset X) (w : I → M → ℚ)
    (v : Root X) (u : I → Root X)
    (one : ∀ U, v.coeff U = menuCoefficient B first fee U)
    (many : ∀ i U, (u i).coeff U = menuCoefficient (D i) (site i) (w i) U)
    (E : X → X → Prop) (date : Unit ⊕ I → ℕ) (inj : Function.Injective date)
    (geo : ∀ y ∈ B, ∀ a ∈ Fintype.piFinset D, let s := unionChoice first site (y,a)
      (∀ i k, date k < date i → Disjoint (s k) (s i)) ∧
      (∀ i k, ∀ x ∈ s i, ∀ z ∈ s k, E x z → date i < date k))
    (common : ∀ i, (u i).edge = v.edge)
    (b inc P : X → ℚ) (hb : ∀ x, 0 ≤ b x) (hi : ∀ x, 0 ≤ inc x)
    (price : ∀ z, b z + inc z + (∑ i, ∑ x, (u i).a x * (u i).edge x z) ≤ P z)
    (ord : ∀ i, selective (u i) P)
    (joint : v.simultaneous P inc) (R : Finset X) :
    (∑ y ∈ B, ∑ a ∈ Fintype.piFinset D, (fee y * ∏ i, w i (a i)) *
      cappedDirect E b v.edge R (first y ∪ univ.biUnion (fun i => site i (a i)))) ≤
      v.H * (∏ i, (u i).H) * plain P R := by
  obtain ⟨is,nd,all,sorted⟩ := newest_first date inj univ
  obtain ⟨l,r,eq,mem,mul,add⟩ := isolate_first is nd all v u
  have costs (z) : finalBase r (fun x => finalBase l b x + inc x) z ≤ P z := by
    have h := price z
    have hs := add (fun t => ∑ x, t.a x * t.edge x z)
    rw [List.map_append,List.sum_append] at hs
    rw [← hs] at h
    rw [finalBase_sum,finalBase_sum]
    exact le_trans (le_of_eq (by ac_rfl)) h
  have sel (t) (ht : t ∈ l ++ r) : selective t P := by
    obtain ⟨i,rfl⟩ := mem t ht
    exact ord i
  refine le_trans (root_total B first fee D site w v u one many E is nd all ?_
    common l r eq b inc P hb hi costs sel joint R) ?_
  · intro y hy a ha
    exact compatible_of_dates E _ date is sorted (geo y hy a ha).1 (geo y hy a ha).2
  · have hm := mul Root.H
    rw [List.map_append,List.prod_append] at hm
    rw [← hm]
    exact le_of_eq (by ac_rfl)

#print axioms root_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
