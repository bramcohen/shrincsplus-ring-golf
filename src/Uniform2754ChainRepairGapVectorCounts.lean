import Uniform2754ChainRepairGapVectorHoles
import Uniform2754ChainRepairGapTrailImage

/-! Secondary counts by trail length and subset degree, with no powerset enumeration. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk.Secondary
open Finset Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable {g : ℤ} {h R : ℕ} {S : Finset Spot}

def paths (g : ℤ) (h R : ℕ) : ℕ → ℤ → ℤ → Finset (List Spot)
  | 0, _, r => if r = stop g h R then {[]} else ∅
  | k+1, l, r =>
    let D := band g h R (slotsHere g h)
    (feasible D (slotsHere g h) (R-1) l r).biUnion fun a =>
      (paths g h R k (r+(R-1 : ℤ)) (D.right a)).image (List.cons a)

theorem mem_paths (g : ℤ) (h R k : ℕ) (l r : ℤ) (xs : List Spot) :
    xs ∈ paths g h R k l r ↔
      (band g h R (slotsHere g h)).Trail (R-1 : ℤ) (stop g h R) l r xs ∧ xs.length = k := by
  induction k generalizing l r xs with
  | zero =>
    rw [paths]
    by_cases eq : r = stop g h R
    · rw [if_pos eq]
      subst r
      rw [mem_singleton]
      constructor
      · rintro rfl; exact ⟨.done,rfl⟩
      · exact fun h => List.length_eq_zero_iff.mp h.2
    · rw [if_neg eq]
      constructor
      · intro e; exact False.elim (notMem_empty _ e)
      · rintro ⟨t,hx⟩
        obtain rfl := List.length_eq_zero_iff.mp hx
        cases t
        contradiction
  | succ k ih =>
    rw [paths,mem_biUnion]
    constructor
    · rintro ⟨a,m,w⟩
      obtain ⟨ys,u,rfl⟩ := mem_image.mp w
      obtain ⟨t,b⟩ := (ih _ _ ys).mp u
      obtain ⟨q,e⟩ := (mem_filter.mp m).2
      exact ⟨.take q e t,by simp [b]⟩
    · rintro ⟨t,b⟩
      cases t with
      | done => simp at b
      | take q e t =>
        exact ⟨_,mem_filter.mpr ⟨q.1,q,e⟩,mem_image.mpr ⟨_,(ih _ _ _).mpr ⟨t,by simpa using b⟩,rfl⟩⟩

def coeff (g : ℤ) (h R : ℕ) (v : Spot → ℚ) (k d : ℕ) (l r : ℤ) :=
  ∑ xs ∈ paths g h R k l r, subsetCost xs.toFinset v d

theorem coeff_zero (v : Spot → ℚ) (d : ℕ) (l r : ℤ) :
    coeff g h R v 0 d l r = if r = stop g h R ∧ d = 0 then 1 else 0 := by
  rw [coeff,paths]
  by_cases eq : r = stop g h R
  · cases d with
    | zero => simp [eq,subsetCost]
    | succ d => simp [eq]
  · simp [eq]

theorem coeff_next (v : Spot → ℚ) (k d : ℕ) (l r : ℤ) :
    let D := band g h R (slotsHere g h)
    coeff g h R v (k+1) d l r =
      ∑ a ∈ feasible D (slotsHere g h) (R-1) l r,
        (coeff g h R v k d (r+(R-1 : ℤ)) (D.right a) +
        (if d=0 then 0 else v a * coeff g h R v k (d-1) (r+(R-1 : ℤ)) (D.right a))) := by
  intro D
  let X := feasible D (slotsHere g h) (R-1) l r
  let W (a : Spot) := paths g h R k (r+(R-1 : ℤ)) (D.right a)
  let P (a : Spot) := (W a).image (List.cons a)
  have dis : Set.PairwiseDisjoint (X : Set Spot) P := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro xs u w
    obtain ⟨_,_,rfl⟩ := mem_image.mp u
    obtain ⟨_,_,e⟩ := mem_image.mp w
    exact ne (List.cons.inj e).1.symm
  rw [coeff,paths,sum_biUnion dis]
  apply sum_congr rfl
  intro a _
  rw [sum_image (fun _ _ _ _ e => (List.cons.inj e).2)]
  cases d with
  | zero => simp [coeff,subsetCost,W,D]
  | succ d =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,coeff,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun xs hx => ?_
    have t := ((mem_paths g h R k _ _ xs).mp hx).1
    have ne : a ∉ xs.toFinset := by
      intro m
      exact lt_irrefl _ (Band.Trail.after _ t a (List.mem_toFinset.mp m)).2.2
    rw [List.toFinset_cons,subsetStep _ _ ne]

theorem upper (a : Grouped.Shape) (R k d : ℕ) (v : Spot → ℚ) (nn : ∀ u, 0 ≤ v u)
    (pos : 0 < R) (room : 0 ≤ stop a.g a.h R) :
    (∑ s ∈ (Grouped.smallSets a R).filter (fun s => s.card=k), subsetCost s v d) ≤
      coeff a.g a.h R v k d (-1) 0 := by
  have nz (s : Finset Spot) : 0 ≤ subsetCost s v d :=
    sum_nonneg fun _ _ => prod_nonneg fun u _ => nn u
  refine le_trans ?_ (imagePrice (paths a.g a.h R k (-1) 0) List.toFinset
    (fun s => subsetCost s v d) (fun xs _ => nz _))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => nz s)
  intro s hs
  obtain ⟨m,sz⟩ := mem_filter.mp hs
  obtain ⟨sub,minimal⟩ := mem_filter.mp m
  obtain ⟨xs,e,nd,t⟩ := represent (mem_powerset.mp sub) minimal pos room
  refine mem_image.mpr ⟨xs,(mem_paths _ _ _ _ _ _ _).mpr ⟨t,?_⟩,e⟩
  rw [← List.toFinset_card_of_nodup nd,e,sz]

#print axioms coeff_zero
#print axioms coeff_next
#print axioms upper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk.Secondary
