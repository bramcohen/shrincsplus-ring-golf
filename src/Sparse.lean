import SplitCost
import OneMeasure
namespace Short2755.Primary.Grid.Join.CoverageSplit
open ShrincsGolfCandidate.CodeW Finset Shared RepairPool Windows Credit Coverage
set_option maxHeartbeats 8000000
variable {U : ℕ}

theorem sparseSum {α : Type} [Fintype α] (keys : List α) (f : α → ℚ)
    (unique : keys.Nodup) (zero : ∀ k, k ∉ keys → f k = 0) :
    (keys.map f).sum = ∑ k, f k := by
  classical
  have h (l : List α) (n : l.Nodup) : (l.map f).sum = ∑ k ∈ l.toFinset, f k := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp n
      rw [List.map_cons,List.sum_cons,List.toFinset_cons,sum_insert (by simpa using a),ih b]
  rw [h keys unique]
  exact sum_subset (subset_univ _) (fun k _ hk => zero k (by simpa using hk))

theorem sparse (keys : List (Pth U)) (p : Pth U → Path)
    (unique : keys.Nodup) (zero : ∀ k, k ∉ keys → lightPath (p k) = 0) :
    Representation (keys.map p) (fun k => lightPath (p k)) := by
  constructor
  · simp only [RepairPool.light,List.map_map,Function.comp_def]
    exact sparseSum _ _ unique zero
  · simp only [List.map_map,Function.comp_def]
    exact sparseSum _ _ unique (fun k hk => by simp [zero k hk])

structure Labelled where
  entry : Entry
  width : ℕ
  keys : List (Pth width)
  paths : Pth width → Growth
  unique : keys.Nodup
  indexed : entry.paths = keys.map paths
  zero : ∀ k, k ∉ keys → lightPath (paths k).direct = 0 ∧ lightPath (paths k).full = 0

noncomputable def detailed (l : Labelled) :=
  let e := l.entry
  let v := fun k => lightPath (l.paths k).direct
  let u := fun k => lightPath (l.paths k).full
  e.weight * ((e.items.map fee).sum +
    (direct v + min (repairs v u) (spare e.paths) - relief (RepairPool.light (old e.paths))) /
      (4*d .equal) + e.residual)

theorem labels (l : Labelled) : l.entry.charge ≤ detailed l := by
  apply charge l.entry (fun k => lightPath (l.paths k).direct) (fun k => lightPath (l.paths k).full)
  · rw [l.indexed,old,List.map_map]
    exact sparse _ (fun k => (l.paths k).direct) l.unique (fun k hk => (l.zero k hk).1)
  · rw [l.indexed,full,List.map_map]
    exact sparse _ (fun k => (l.paths k).full) l.unique (fun k hk => (l.zero k hk).2)

theorem entries (ls : List Labelled) :
    ((ls.map Labelled.entry).map Entry.charge).sum ≤ (ls.map detailed).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih => exact add_le_add (labels l) ih

theorem fromList {w : Row} {r : Raw} (b : Measure.Inactive w r)
    (ls : List Labelled) (z : ℚ) (hz : 0 ≤ z)
    (first : Measure.mean (ls.map Labelled.entry) + z ≤ Flex.ratio*(part true w).m)
    (cap : (ls.map detailed).sum + z ≤ Flex.active w) :
    Flex.Bounds w (Measure.pool r (ls.map Labelled.entry) z) := by
  apply connect (Measure.witness b _ _ hz first)
  exact (add_le_add (entries ls) le_rfl).trans cap
#print axioms sparse
#print axioms labels
#print axioms fromList
end Short2755.Primary.Grid.Join.CoverageSplit
