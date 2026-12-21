import Uniform2754OrderedPoolScheduled
import Uniform2754OrderedKeptDraw
import Uniform2754OrderedThree
import Uniform2754OrderedPinAverage

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch
open OrderedClass _root_.Uniform2754.OrderedMenu
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

def shapes (j : ℕ) (m : Fin 9) := templates (min 11 (45-j)) (m.val+3)

theorem shape_data {j n : ℕ} {m : Fin 9} {g : List Tile}
    (hj : j < 36) (hn : 29 ≤ n) (hm : m.val < 8) (hg : g ∈ shapes j m) :
    g.length = m.val+3 ∧ g.length ≤ n ∧
    OrbitLimits.Suffix.AnyCut.Forest.Physical.fits g ∧ 3 ≤ Cover.Reach.early g := by
  obtain ⟨len,legal⟩ := template_fits hg
  refine ⟨len,by omega,legal,?_⟩
  exact Cover.Reach.three (h:=min 11 (45-j)) (cap:=min (min 11 (45-j)) (m.val+3-1))
    (n:=m.val+3) (by omega) (by omega) (by omega) (by omega) (List.mem_toFinset.mp hg)

def drawnRate (S : Schedule) (k : Fin 3) (n j : ℕ) (m : Fin 9)
    (g : List Tile) (h : g.length ≤ n) :=
  avg fun y => avg fun X => probability (keptDraw S k n j m y g h X)

def shapeTotal (Q : Fin 3 → ℕ → ℕ → Fin 9 → List Tile → ℚ)
    (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  ∑ g ∈ shapes j m, (n.descFactorial g.length : ℚ) * Q k n j m g

theorem retained_of_draws (S : Schedule) (symm : symmetric S)
    (Q : Fin 3 → ℕ → ℕ → Fin 9 → List Tile → ℚ)
    (control : ∀ k n j m, Link.Cell k (n-1) j m → ¬ proj k n j m →
      ∀ g ∈ shapes j m, ∀ h : g.length ≤ n, 3 ≤ Cover.Reach.early g →
        drawnRate S k n j m g h ≤ Q k n j m g)
    (book : ∀ k n j m, Link.Cell k (n-1) j m → ¬ proj k n j m →
      shapeTotal Q k n j m * scale k j (n-1) ≤ allowance k j m.val (n-1)) :
    Retained := by
  let fallback := fun (k : Fin 3) j (a e : ℕ) =>
    shapeTotal Q k (e+1) j ⟨a%9,Nat.mod_lt _ (by decide)⟩
  refine ⟨S,fallback,?_⟩
  intro k n j m hc ho
  have lo := (cell_range hc).1
  have hj : j < 36 := by
    rcases hc.1 with ⟨_,_,h⟩|⟨_,_,h⟩ <;> omega
  refine reviewed_of_shapes S k n j m symm _ (le_trans (b:=shapeTotal Q k n j m) ?_ ?_)
  · apply sum_le_sum
    intro g hg
    obtain ⟨_,h,legal,three⟩ := shape_data (m:=m) (n:=n) hj (by omega)
      (short_menu k n j m hc ho) hg
    simp_rw [shape_eq S k n j m _ g legal h]
    rw [←Pins.times]
    exact mul_le_mul_of_nonneg_left (control k n j m hc ho g hg h three) (by positivity)
  unfold limit
  split
  · have e : n-1+1=n := by omega
    simp only [fallback,e,Nat.mod_eq_of_lt m.isLt,le_refl]
  next h => exact (le_div_iff₀ (lt_of_le_of_ne (scale_nn k j _) (Ne.symm h))).mpr (book k n j m hc ho)

#print axioms retained_of_draws
end
end Uniform2754.PriceBridge.OrderedReserve
