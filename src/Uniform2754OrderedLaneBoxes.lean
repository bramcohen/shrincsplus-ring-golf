import Uniform2754OrderedLaneProduct
namespace Uniform2754.OrderedAssign.Placement
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29
open Contacts Finset Partial Partial.Ordered Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {X : Type} {i lag h m : ℕ} {g : List Cover.Tile}

/-- Data for one rectangle of marked tickets. The remaining factors are
summed into the prefix and suffix budget for the fixed assignment. -/
structure Box (p : X → Path) (w : Path) (i lag : ℕ) (g : List Cover.Tile)
    (a : Placement.Plan g.length) where
  U : Fin g.length → Finset X
  c : Fin g.length → ℚ
  pins : Fin g.length → Pin
  old : ∀ b, Sparse p blank (U b) (i+1+(g.get b).1) (c b)
  marks : ∀ b, ∀ v ∈ U b, markAt (p v) w i (g.get b).1 (g.get b).2
  hits : ∀ b, ∀ v ∈ U b, firstVisit (p v) w i lag g b (a b) (pins b)
  weight : ℚ
  nn : 0 ≤ weight

variable {p : X → Path} {w : Path}

def volume {a : Placement.Plan g.length} (B : Box p w i lag g a) :=
  B.weight * ((Fintype.piFinset B.U).card:ℚ)

def base {a : Placement.Plan g.length} (B : Box p w i lag g a) :=
  B.weight * ∏ b, B.c b

abbrev Places (q k A B C D : ℕ) (a : Placement.Plan m) :=
  Choices a B C D (freeSlots q k m (assignCount A B C (Placement.count a 1) (Placement.count a 2)))

theorem join (hg : g ∈ Cover.routes h (min h (m-1)) m (-1) 0)
    (short : m ≤ 10) (date : i+1 ≤ 32) (P : ℕ → ℚ) (q k A B C D : ℕ)
    {ι : Type} [Fintype ι]
    (R : ∀ a : Placement.Plan g.length, Places q k A B C D a → ι → Box p w i lag g a)
    (budget : ∀ a c, (∑ u, base (R a c u)) ≤
      P (assignCount A B C (Placement.count a 1) (Placement.count a 2)) /
        2048^(D-Placement.count a 3)) :
    (∑ a, ∑ c, ∑ u, volume (R a c u)) ≤
      rows P q k g.length A B C D lag (fun b => (g.get b).1) := by
  refine paid P q k A B C D lag _ (fun a c => ∑ u, volume (R a c u)) ?_
  intro a c
  have nn (b : Fin g.length) : 0 ≤ laneWeights lag g.length b.val (g.get b).1 (a b) := by
    unfold laneWeights
    split
    · norm_num
    exact (laneFee_pos ..).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget a c) (prod_nonneg fun b _ => nn b))
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  let V := R a c u
  have depth (b : Fin g.length) : (g.get b).1+2 ≤ m := by
    have t := ((Cover.route_bounds (min_le_left _ _) hg).2 _ (List.get_mem g b)).1
    omega
  have e := laneProduct (min_le_left _ _) hg short date lag a V.pins V.U V.c
    V.old V.marks V.hits depth
  exact (mul_le_mul_of_nonneg_left e V.nn).trans_eq (by unfold base;dsimp only [V];ring)
#print axioms join
end
end Uniform2754.OrderedAssign.Placement
