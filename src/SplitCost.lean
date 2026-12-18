import Revised
import CombinedPaths
namespace Short2755.Primary.Grid.Join.CoverageSplit
open ShrincsGolfCandidate.CodeW Finset Shared RepairPool Combination EndPairs
set_option maxHeartbeats 7000000
variable {U : ℕ}

-- A sparse representation needs both moment identities. Matching total
-- mass alone would allow two labels to be merged, dropping their cross term.
structure Representation (ps : List Path) (v : Pth U → ℚ) : Prop where
  total : RepairPool.light ps = ∑ p, v p
  diag : (ps.map fun p => lightPath p ^ 2).sum = ∑ p, v p ^ 2

theorem square (ps : List Path) :
    cross ps + (ps.map fun p => lightPath p ^ 2).sum = RepairPool.light ps ^ 2 := by
  unfold RepairPool.light
  induction ps with
  | nil => simp [cross]
  | cons p ps ih =>
    simp only [cross,List.map_cons,List.sum_cons]
    linarith only [ih]

noncomputable def off (v : Pth U → ℚ) :=
  ∑ p, ((∑ q, v p * v q) - v p * v p)

theorem represented {ps : List Path} {v : Pth U → ℚ} (h : Representation ps v) :
    cross ps = off v := by
  have t := square ps
  rw [h.total,h.diag] at t
  unfold off
  simp only [sum_sub_distrib,← mul_sum,← sum_mul,← sq]
  exact eq_sub_of_add_eq t

open scoped Classical in
noncomputable def row (p : Pth U) (f : Pth U → ℚ) :=
  (∑ q ∈ univ.filter (fun q => ¬Deep.before p q 2), f q) +
  (∑ k ∈ Ico 2 11, Deep.piece p f k) + Deep.piece p f 11 + Deep.piece p f 12 +
  (∑ b ∈ group (last p) 1, f (changeLast p b)) +
  (∑ b ∈ group (last p) 2, f (changeLast p b)) +
  (∑ b ∈ group (last p) 3, f (changeLast p b))

theorem rowEq (p : Pth U) (f : Pth U → ℚ) :
    row p f = (∑ q, f q) - f p := by
  classical
  have h := fullSplit p f (fun _ => f)
  have z : early p (fun _ _ => (0:ℚ)) = 0 := by simp [early,Deep.piece]
  simp only [sub_self,z,add_zero] at h
  unfold row
  unfold early at h
  linarith only [h]

noncomputable def direct (v : Pth U → ℚ) :=
  ∑ p, row p (fun q => v p * v q)
noncomputable def repairs (v u : Pth U → ℚ) :=
  ∑ p, row p (fun q => u p * u q - v p * v q)

theorem directEq (v : Pth U → ℚ) : direct v = off v := by
  simp only [direct,rowEq,off]

theorem repairsEq (v u : Pth U → ℚ) : repairs v u = off u - off v := by
  unfold repairs off
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [rowEq,sum_sub_distrib]
  ring

-- Price every first-difference class, including all repaired partners.
-- Restoring every path to heavy gives a second ceiling on the increase.
theorem charge (e : Entry) (v u : Pth U → ℚ)
    (h : Representation (old e.paths) v) (k : Representation (full e.paths) u) :
    e.charge ≤ e.weight * ((e.items.map fee).sum +
      (direct v + min (repairs v u) (spare e.paths) - relief (RepairPool.light (old e.paths))) /
        (4*d .equal) + e.residual) := by
  have a := adjust (show RepairPool.light (old e.paths) ≤ gross (old e.paths) from (pairs _).2.1)
  rw [sub_div, ← add_sub_assoc, decomposition] at a
  have eq : direct v = cross (old e.paths) := (directEq v).trans (represented h).symm
  have er : repairs v u = newCross e.paths := by
    rw [repairsEq,←represented h,←represented k]
    exact sub_eq_of_eq_add' (crossSplit _)
  rw [eq,er]
  apply mul_le_mul_of_nonneg_left _ e.pos
  apply add_le_add _ (min_le_left _ _)
  apply le_trans (add_le_add a (min_le_right _ _))
  rw [sub_div,add_div]
  ring_nf
  exact le_rfl
#print axioms represented
#print axioms rowEq
#print axioms charge
end Short2755.Primary.Grid.Join.CoverageSplit
