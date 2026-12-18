import KnotOrder
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
variable {m s : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s)
include hm hs
theorem gridOrder (l : List Knot) : (∀ j, 0 ≤ grid m s l j) ∧ Antitone (grid m s l) := by
  induction l with
  | nil =>
    constructor
    · intro j
      have hd := (repricing .equal).1
      have rp := rhoP
      rw [grid]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (RootIndividual.admissible _ _ hm)) hm)
        (mul_nonneg (by positivity) (by positivity))
    · intro a b h
      rw [grid,grid]
      exact unitMono hm hs (pow_nonneg rhoP.le _) (pow_le_pow_of_le_one rhoP.le rhoL.le h)
  | cons k l ih =>
    have p := mul_nonneg k.t0 (pow_nonneg rhoP.le k.j)
    have q := mul_nonneg (sub_nonneg.mpr k.t1) (pow_nonneg rhoP.le (k.j+1))
    constructor
    · intro j
      rw [grid]
      exact add_nonneg (mul_nonneg p (ih.1 _)) (mul_nonneg q (ih.1 _))
    · intro a b h
      rw [grid,grid]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih.2 (min_le_min le_rfl (Nat.add_le_add_right h _))) p)
        (mul_le_mul_of_nonneg_left (ih.2 (min_le_min le_rfl (Nat.add_le_add_right h _))) q)

theorem gridStep (l : List Knot) (a b : Knot) (h : a.val ≤ b.val) (j : ℕ) :
    grid m s (a::l) j ≤ grid m s (b::l) j := by
  have t := gridOrder hm hs l
  have z : Antitone (fun n : ℕ => rho^n * grid m s l (min 242 (j+n))) :=
    fun _ _ p => mul_le_mul (pow_le_pow_of_le_one rhoP.le rhoL.le p)
      (t.2 (min_le_min le_rfl (Nat.add_le_add_left p _))) (t.1 _) (pow_nonneg rhoP.le _)
  simpa only [blend,grid,mul_assoc] using orderedBlend z a b h

theorem gridMap (u v : Index → Knot) (h : ∀ a, (u a).val ≤ (v a).val) (l : List Index) (j : ℕ) :
    grid m s (l.map u) j ≤ grid m s (l.map v) j := by
  induction l generalizing j with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.map_cons,List.map_cons]
    apply (gridStep hm hs _ _ _ (h a) j).trans
    rw [grid,grid]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (mul_nonneg (v a).t0 (pow_nonneg rhoP.le _)))
      (mul_le_mul_of_nonneg_left (ih _) (mul_nonneg (sub_nonneg.mpr (v a).t1) (pow_nonneg rhoP.le _)))
#print axioms gridMap
end
end Short2755.Primary.Trio.Track.Both
