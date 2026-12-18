import Uniform2754ChainRimSeat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Assignment Pool Pool.BidRow Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {J : Type} [Fintype J] [DecidableEq J] {q d e r : ℕ}

variable {D N : Type} [Fintype D] [DecidableEq D] [DecidableEq N]

omit [Fintype D] in
theorem paidFiltered (g : D → Cost) (V : Finset D) (L : List D) :
    Assignment.paid g V L = ((L.filter (· ∈ V)).map fun d => (g d).2).prod := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a ∈ V <;> simp [Assignment.paid,h,ih]

theorem paidProd (g : D → Cost) (V : Finset D) (L : List D) (h : L.Nodup) (full : L.toFinset = univ) :
    Assignment.paid g V L = ∏ d ∈ V,(g d).2 := by
  rw [paidFiltered,←List.prod_toFinset _ (h.filter _)]
  have eq : (L.filter (· ∈ V)).toFinset = V := by
    ext x
    have hx : x ∈ L := List.mem_toFinset.mp (by rw [full];exact mem_univ _)
    simp [hx]
  rw [eq]

omit [Fintype D] in
theorem keepFilter (g : D → Cost) (V : Finset D) (L : List D) :
    Assignment.keep g V L = (L.filter (· ∉ V)).map g := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a ∈ V <;> simp [Assignment.keep,h,ih]

omit [Fintype D] in
theorem plainProd (V : Finset D) (m : D ↪ N) (g : D → Cost) (n : N)
    (off : ∀ d ∈ V,m d ≠ n) :
    (∏ d ∈ V,if m d = n then (g d).2 else 1) = 1 :=
  prod_eq_one fun i hi => if_neg (off i hi)

omit [Fintype D] [DecidableEq D] in
theorem ownProd (V : Finset D) (m : D ↪ N) (g : D → Cost) (i : D) (hi : i ∈ V) :
    (∏ d ∈ V,if m d = m i then (g d).2 else 1) = (g i).2 := by
  simp only [m.injective.eq_iff,prod_ite_eq',if_pos hi]

theorem scalar (U : Finset N) (V : Finset D) (m : D ↪ N) (k : N ↪ J)
    (g : D → Cost) (base : N → ℚ) (K : J → ℚ × Cost)
    (L : List D) (h : L.Nodup) (full : L.toFinset = univ)
    (Z : List J) (nd : Z.Nodup) (all : ∀ j,j ∈ Z)
    (inPool : ∀ d ∈ V,m d ∈ U)
    (ordinary : ∀ j,j ∉ U.image k → (K j).1 = 1)
    (price : ∀ n ∈ U,(K (k n)).1 = base n * ∏ d ∈ V,if m d = n then (g d).2 else 1) :
    ((Z.map K).map Prod.fst).prod = (∏ n ∈ U,base n) * Assignment.paid g V L := by
  have eq : Z.toFinset = univ := by ext j; simp [all j]
  rw [List.map_map,←List.prod_toFinset _ nd,eq,
    ←Finset.prod_subset (f:=Prod.fst ∘ K) (subset_univ (U.image k)) (fun j _ hj => ordinary j hj),
    Finset.prod_image k.injective.injOn,paidProd g V L h full]
  simp only [Function.comp_def]
  rw [Finset.prod_congr rfl price, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun d hd => by rw [prod_ite_eq,if_pos (inPool d hd)]

#print axioms scalar
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
