import Uniform2754HighSourceOrderedEventOrdEarlyLetter
import Uniform2754HighSourceOrderedEventOrdEarlyWalk

/-! A paired slice determines a unique accepting path from the vacant
root back to itself. Its transition product pays all optional sites and
exactly one bond for each occupied neighbor edge. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {R : ℕ → Slice} {S : Slice} {b : ℕ → ℚ} {r : Pin → ℝ}
  {A : Finset Pin} {t : ℕ} {x : Site}

theorem along_walk (hs : S ∈ allowed R 36 A t) (n : ℕ) (u : Site) :
    Scan.weight (matrix b r A t) (state S) ((walk u n).map sh) (state S u)
      (state S (sh^[n] u)) =
    ((walk u n).map fun y => fee b t S y * emit r A t S (sh y)).prod := by
  induction n generalizing u with
  | zero => simp [walk,Scan.weight]
  | succ n ih =>
    simp only [walk_succ, List.map_cons, List.map_cons, Scan.weight, List.prod_cons,
      Function.iterate_succ_apply, ih, letter_eq hs]

theorem full_walk (hs : S ∈ allowed R 36 A t) (hx : x ∈ R t) :
    Scan.weight (matrix b r A t) (state S) ((walk x 2049).map sh) 0 0 =
      dayWeight b r A t S := by
  have hx0 : state S x = 0 :=
    (state_zero S x).mpr fun h => ((mem_filter.mp hs).2.2.2 x h).1 hx
  have h := along_walk (b:=b) (r:=r) hs 2049 x
  rw [walk_end, hx0, walk_prod, charges] at h
  exact h

theorem daily_bound (hb : ∀ i, 0 ≤ b i) (hr : ∀ p, 0 ≤ r p)
    (hx : x ∈ R t) (A : Finset Pin) :
    (∑ S ∈ allowed R 36 A t, dayWeight b r A t S) ≤
      Scan.product (matrix b r A t) ((walk x 2049).map sh) 0 0 := by
  let l := (walk x 2049).map sh
  have hi (Y : Slice) (_ : Y ∈ allowed R 36 A t) (Z : Slice) (_ : Z ∈ allowed R 36 A t)
      (he : ∀ y ∈ l, state Y y = state Z y) : Y = Z := by
    ext y
    have h := he y (read_all x y)
    have hn : y ∉ Y ↔ y ∉ Z := by rw [← state_zero, ← state_zero, h]
    exact not_iff_not.mp hn
  refine le_trans (le_of_eq ?_) (Scan.weight_le _ (matrix_nn hb hr) l _ state hi 0 0)
  exact sum_congr rfl fun S hs => (full_walk hs hx).symm

theorem daily_blocks (hb : ∀ i, 0 ≤ b i) (hr : ∀ p, 0 ≤ r p)
    (hx : x ∈ R t) (A : Finset Pin) (blocks : List (List Site))
    (hl : blocks.flatten = (walk x 2049).map sh) :
    (∑ S ∈ allowed R 36 A t, dayWeight b r A t S) ≤
      Scan.product (Scan.product (matrix b r A t)) blocks 0 0 := by
  rw [← Scan.compress, hl]
  exact daily_bound hb hr hx A

#print axioms daily_blocks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
