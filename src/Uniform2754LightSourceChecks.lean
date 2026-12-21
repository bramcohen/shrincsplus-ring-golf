import Uniform2754T2Sources
import Uniform2754LightSlotSource

/-! UNTESTED. Local integer checks for the source predicates. Each
matrix row and each arrival window can be verified independently. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paired Reuse Paths
open _root_.Uniform2754.LightSlotGrid
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

def matrixRowCheck (u b q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (k : ℕ) (h : Bool) (g d : ℕ) : Bool :=
  (List.range (min 8 (q-k) + 1)).all fun n =>
    (List.range (n+1)).all fun e =>
      decide (slotLiteral u b q k n e h next g d ≤
        digit (((2*k+h.toNat)*6+g)*4+d) (n*(n+1)/2+e))

theorem matrix_of_rows (u b q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (rows : ∀ k ≤ q, ∀ h : Bool, ∀ g < 6, ∀ d < 4,
      matrixRowCheck u b q next digit k h g d = true) :
    MatrixSource u b q next digit := by
  intro k h g hg d hd n hn ok e he
  have row := rows k (by omega) h g hg d hd
  simp only [matrixRowCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at row
  exact row n (by omega) e (by omega)

#print axioms matrix_of_rows

def profileCheck (u b q : ℕ) (coeff : Window → ℕ → ℕ → ℕ) (w : Window) : Bool :=
  let grid := arrivalGrid u b q w
  (List.range (min 8 (q-w.k-w.x) + 1)).all fun n =>
    (List.range (n+1)).all fun e =>
      decide (2^32 * gridDigit grid n e ≤ coeff w n e * (den u b / 4096)^n)

theorem profile_of_windows (u b q : ℕ) (coeff : Window → ℕ → ℕ → ℕ)
    (checks : ∀ w, domain q w → profileCheck u b q coeff w = true) :
    ProfileSource u b q coeff := by
  intro w hw n hn ok e he
  have test := checks w hw
  simp only [profileCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at test
  obtain ⟨size, _, _, _, _, hy, hz⟩ := hw
  have hc := groups_le w u b q size hy hz
  rw [arrival_eq, ← arrivalGrid_eq u b q w hc n e hn (by omega) he]
  exact test n (by omega) e (by omega)

#print axioms profile_of_windows

/-- Contract a matrix column against the continuation menu of the
stepped window. The same scale works even when the step clips y. -/
def rowMenu (q : ℕ) (next : Menu) (w : Window) (n : ℕ) :=
  slotMenuRow S q (w.k+n) w next (fun g d x y => next g (4+16*d+4*x+y))

theorem price_step (q : ℕ) (next : Menu) (w : Window) (n s : ℕ) (j : Bool) (t : Fin 4)
    (hs : s ≤ w.k+n) (hc : w.k+w.x+n ≤ q) :
    S^(w.x+w.y) * P q next j true
      (Paired.Duty.fullStep w q (w.k+n) s (slotHitIndex (w.k+n) s t)) =
      rowMenu q next w n (slotGroupIndex s j) (slotHitIndex (w.k+n) s t) *
        next (slotGroupIndex s j) 0 ^ s * next (slotGroupIndex s j) 1 ^ (w.k+n-s) *
          S^(q-(w.k+n)) := by
  exact slot_menu_step S q (w.k+n) s w j t next
    (fun g d x y => next g (4+16*d+4*x+y)) (P q next) (fun _ _ => rfl) hs (by omega)

theorem matrix_weight (u b q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (mat : MatrixSource u b q next digit) (w : Window) (h : Bool)
    (n e : ℕ) (hn : n ≤ 8) (hc : w.k+w.x+n ≤ q) (he : e ≤ n) :
    4096^(q-n) * (16*radix b)^(q-(w.k+n)) *
      (S^(w.x+w.y) * _root_.Uniform2754.LightCost.eWeight w.k n (stepWord u b w h)
        (stepNext q w (P q next) n) e) ≤
      ∑ g ∈ range 6, ∑ d ∈ range 4, rowMenu q next w n g d *
        digit (((2*w.k+h.toNat)*6+g)*4+d) (n*(n+1)/2+e) := by
  exact slot_literal_bound u b q n e (S^(w.x+w.y)) w h (P q next) next (rowMenu q next w n)
    (fun g d => digit (((2*w.k+h.toNat)*6+g)*4+d) (n*(n+1)/2+e))
    (fun s hs j t => (price_step q next w n s j t hs hc).le)
    (fun g hg d hd => mat w.k h g hg d hd n hn (by omega) e he)

#print axioms price_step
#print axioms matrix_weight

open _root_.Uniform2754.LightSlotTail

def matrixCharge (q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ) (w : Window) (h : Bool)
    (n e : ℕ) :=
  ∑ g ∈ range 6, ∑ d ∈ range 4, rowMenu q next w n g d *
    digit (((2*w.k+h.toNat)*6+g)*4+d) (n*(n+1)/2+e)

theorem kept_of_matrix (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (hd : 4096 ∣ den u b)
    (mat : MatrixSource u b q next digit) (prof : ProfileSource u b q coeff)
    (h : Bool) (w : Window) (hw : domain q w)
    (check : 1999 * ((den u b / 4096)^q *
      (∑ n ∈ range (min 8 q + 1), ∑ e ∈ range (n+1),
        matrixCharge q next digit w h n e * coeff w n e)) ≤
      2^32 * S^(w.x+w.y) * (2000 * budget u b q p h w)) :
    1999 * (∑ n ∈ range (min 8 q + 1), cost u b q next h w n) ≤
      2000 * budget u b q p h w := by
  have hc := groups_le w u b q hw.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
  have bound := kept_packed_cost q (min 8 q) u b (S^(w.x+w.y)) w h (P q next)
    (coeff w) (matrixCharge q next digit w h) (min_le_right _ _) hd hc
    (fun n hn ok e he => by
      rw [← arrival_eq]
      exact prof w hw n (by omega) ok e he)
    (fun n hn ok e he => matrix_weight u b q next digit mat w h n e (by omega) ok he)
  have hs : 0 < S := by unfold S; positivity
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^32 * S^(w.x+w.y))
  rw [Nat.mul_left_comm _ 1999]
  exact (Nat.mul_le_mul_left 1999 bound).trans check

#print axioms kept_of_matrix

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
