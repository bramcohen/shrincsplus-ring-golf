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

theorem kept_of_matrix_at (u b q cut : ℕ) (hcut : cut ≤ min 8 q) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (hd : 4096 ∣ den u b)
    (mat : MatrixSource u b q next digit) (prof : ProfileSource u b q coeff)
    (h : Bool) (w : Window) (hw : domain q w)
    (check : 1999 * ((den u b / 4096)^q *
      (∑ n ∈ range (cut + 1), ∑ e ∈ range (n+1),
        matrixCharge q next digit w h n e * coeff w n e)) ≤
      2^32 * S^(w.x+w.y) * (2000 * budget u b q p h w)) :
    1999 * (∑ n ∈ range (cut + 1), cost u b q next h w n) ≤
      2000 * budget u b q p h w := by
  have hc := groups_le w u b q hw.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
  have bound := kept_packed_cost q cut u b (S^(w.x+w.y)) w h (P q next)
    (coeff w) (matrixCharge q next digit w h) (by omega) hd hc
    (fun n hn ok e he => by
      rw [← arrival_eq]
      exact prof w hw n (by omega) ok e he)
    (fun n hn ok e he => matrix_weight u b q next digit mat w h n e (by omega) ok he)
  have hs : 0 < S := by unfold S; positivity
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^32 * S^(w.x+w.y))
  rw [Nat.mul_left_comm _ 1999]
  exact (Nat.mul_le_mul_left 1999 bound).trans check

theorem kept_of_matrix (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (hd : 4096 ∣ den u b)
    (mat : MatrixSource u b q next digit) (prof : ProfileSource u b q coeff)
    (h : Bool) (w : Window) (hw : domain q w)
    (check : 1999 * ((den u b / 4096)^q *
      (∑ n ∈ range (min 8 q + 1), ∑ e ∈ range (n+1),
        matrixCharge q next digit w h n e * coeff w n e)) ≤
      2^32 * S^(w.x+w.y) * (2000 * budget u b q p h w)) :
    1999 * (∑ n ∈ range (min 8 q + 1), cost u b q next h w n) ≤
      2000 * budget u b q p h w :=
  kept_of_matrix_at u b q (min 8 q) le_rfl p next digit coeff hd mat prof h w hw check

#print axioms kept_of_matrix

def tailMenu (u b q : ℕ) (next : Menu) (w : Window) (n : ℕ) (i : ℕ × ℕ) :=
  (den u b / 4096)^(q-n) * rowMenu q next w n i.1 i.2

def tailPart (u b q : ℕ) (next : Menu) (h : Bool) (w : Window) (n e : ℕ) (i : ℕ × ℕ) :=
  if w.k+w.x+n ≤ q then slotLiteral u b q w.k n e h next i.1 i.2 else 0

/-- Apply the source check for a single window, with separate maxima
over e for each of the 24 components above the packed cutoff. -/
theorem stage_window_at (u b q cut : ℕ) (hcut : cut ≤ min 8 q) (p next : Menu) (h : Bool) (w : Window)
    (hw : domain q w) (hd : 4096 ∣ den u b)
    (upper : ℕ → ℕ × ℕ → ℕ)
    (hmax : ∀ n, cut + 1 ≤ n → n ≤ q → ∀ e ≤ n, ∀ i ∈ (range 6 ×ˢ range 4),
      tailPart u b q next h w n e i ≤ upper n i)
    (kept : 1999 * (∑ n ∈ range (cut + 1), cost u b q next h w n) ≤
      2000 * budget u b q p h w)
    (tail : 2000 * packedSpill q cut
        (Paired.Duty.RefinedGate.ArrivalExpansion.groups w u b q)
        (groupedCap (fun _ => range 6 ×ˢ range 4) (tailMenu u b q next w) upper) ≤
          S^(w.x+w.y) * budget u b q p h w) :
    999 * (∑ n ∈ range (q+1), cost u b q next h w n) ≤ 1000 * budget u b q p h w := by
  have hs : 0 < S := by unfold S; positivity
  have hc := groups_le w u b q hw.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
  have parts (n : ℕ) (_ : cut + 1 ≤ n) (_ : n ≤ q) (e : ℕ) (_ : e ≤ n) :
      S^(w.x+w.y) * weightAt q (den u b) (16*radix b) w (stepWord u b w h)
        (stepNext q w (P q next)) n e ≤
      ∑ i ∈ (range 6 ×ˢ range 4), tailMenu u b q next w n i * tailPart u b q next h w n e i := by
    by_cases ok : w.k+w.x+n ≤ q
    · simp only [tailMenu, tailPart, if_pos ok]
      exact slot_tail_parts u b q n e (S^(w.x+w.y)) w h (P q next) next (rowMenu q next w n)
        hd (fun _ s hsc j t => (price_step q next w n s j t hsc ok).le)
    · simp [weightAt, ok]
  have result := grouped_step q cut u b (den u b) (16*radix b) (S^(w.x+w.y)) 1
    (budget u b q p h w) (by omega) (by positivity) w (stepWord u b w h)
    (stepNext q w (P q next)) hc (fun _ => range 6 ×ˢ range 4) (tailMenu u b q next w)
    upper (tailPart u b q next h w) parts hmax
  simp only [one_mul] at result
  simp only [cost, sliced_bill] at kept ⊢
  exact result kept tail

theorem stage_window (u b q : ℕ) (p next : Menu) (h : Bool) (w : Window)
    (hw : domain q w) (hd : 4096 ∣ den u b)
    (upper : ℕ → ℕ × ℕ → ℕ)
    (hmax : ∀ n, min 8 q + 1 ≤ n → n ≤ q → ∀ e ≤ n, ∀ i ∈ (range 6 ×ˢ range 4),
      tailPart u b q next h w n e i ≤ upper n i)
    (kept : 1999 * (∑ n ∈ range (min 8 q + 1), cost u b q next h w n) ≤
      2000 * budget u b q p h w)
    (tail : 2000 * packedSpill q (min 8 q)
        (Paired.Duty.RefinedGate.ArrivalExpansion.groups w u b q)
        (groupedCap (fun _ => range 6 ×ˢ range 4) (tailMenu u b q next w) upper) ≤
          S^(w.x+w.y) * budget u b q p h w) :
    999 * (∑ n ∈ range (q+1), cost u b q next h w n) ≤ 1000 * budget u b q p h w :=
  stage_window_at u b q (min 8 q) le_rfl p next h w hw hd upper hmax kept tail

#print axioms stage_window

/-- Each omitted row uses its own maximum over early arrivals for
each component. The menu weights are applied after taking maxima. -/
def tailPeak (u b q : ℕ) (next : Menu) (h : Bool) (w : Window) (n : ℕ) (i : ℕ × ℕ) :=
  (range (n+1)).sup fun e => tailPart u b q next h w n e i

theorem stage_with_cuts (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (hd : 4096 ∣ den u b)
    (mat : MatrixSource u b q next digit) (prof : ProfileSource u b q coeff)
    (cut : Window → ℕ) (small : ∀ w, domain q w → cut w ≤ min 8 q)
    (kept : ∀ h w, domain q w →
      1999 * ((den u b / 4096)^q * (∑ n ∈ range (cut w + 1), ∑ e ∈ range (n+1),
        matrixCharge q next digit w h n e * coeff w n e)) ≤
          2^32 * S^(w.x+w.y) * (2000 * budget u b q p h w))
    (tail : ∀ h w, domain q w →
      2000 * packedSpill q (cut w) (Paired.Duty.RefinedGate.ArrivalExpansion.groups w u b q)
        (groupedCap (fun _ => range 6 ×ˢ range 4) (tailMenu u b q next w)
          (tailPeak u b q next h w)) ≤ S^(w.x+w.y) * budget u b q p h w) :
    Stage u b q p next := by
  intro h w hw
  refine stage_window_at u b q (cut w) (small w hw) p next h w hw hd (tailPeak u b q next h w) ?_
    (kept_of_matrix_at u b q (cut w) (small w hw) p next digit coeff hd mat prof h w hw (kept h w hw)) (tail h w hw)
  intro n _ _ e he i _
  unfold tailPeak
  exact Finset.le_sup (f := fun j => tailPart u b q next h w n j i)
    (mem_range.mpr (Nat.lt_succ_of_le he))

theorem stage_of_matrix_profile (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (hd : 4096 ∣ den u b)
    (mat : MatrixSource u b q next digit) (prof : ProfileSource u b q coeff)
    (kept : ∀ h w, domain q w →
      1999 * ((den u b / 4096)^q * (∑ n ∈ range (min 8 q + 1), ∑ e ∈ range (n+1),
        matrixCharge q next digit w h n e * coeff w n e)) ≤
          2^32 * S^(w.x+w.y) * (2000 * budget u b q p h w))
    (tail : ∀ h w, domain q w →
      2000 * packedSpill q (min 8 q) (Paired.Duty.RefinedGate.ArrivalExpansion.groups w u b q)
        (groupedCap (fun _ => range 6 ×ˢ range 4) (tailMenu u b q next w)
          (tailPeak u b q next h w)) ≤ S^(w.x+w.y) * budget u b q p h w) :
    Stage u b q p next :=
  stage_with_cuts u b q p next digit coeff hd mat prof (fun _ => min 8 q)
    (fun _ _ => le_rfl) kept tail

#print axioms stage_of_matrix_profile

open _root_.Uniform2754.LightSlotRuns

/-- Turn a packed comparison into the kept inequality of
stage_of_matrix_profile. The same 45-field layout covers q < 8 because
the extra rows contribute nonnegative terms. -/
theorem matrix_check_of_field_at (u b q cut N L : ℕ)
    (rows : cut < N) (len : L = N*(N+1)/2) (hL : 0 < L) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (w : Window) (h : Bool)
    (width g M m : ℕ) (c : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (hg : g < width) (hm : m < M)
    (zero : ∀ i, L ≤ i → c i = 0)
    (safe : ∀ r, _root_.Uniform2754.LightKronecker.conv c (fieldDigits L M a) r < 2^g)
    (fields : ∀ n ≤ cut, ∀ e ≤ n,
      matrixCharge q next digit w h n e * coeff w n e ≤
        c ((L-1)-(n*(n+1)/2+e)) * a m (n*(n+1)/2+e))
    (check : 1999 * ((den u b / 4096)^q *
      (((_root_.Alias29.Radix.encode (2^width) L c *
         _root_.Alias29.Radix.encode (2^width) (L*M) (fieldDigits L M a)) >>>
        (width*(L-1))) / (2^(L*width))^m % 2^g)) ≤
      2^32 * S^(w.x+w.y) * (2000 * budget u b q p h w)) :
    1999 * ((den u b / 4096)^q * (∑ n ∈ range (cut + 1), ∑ e ∈ range (n+1),
      matrixCharge q next digit w h n e * coeff w n e)) ≤
      2^32 * S^(w.x+w.y) * (2000 * budget u b q p h w) := by
  have read := shifted_triangle N L width g M m len hL hg hm c a zero safe
  rw [read] at check
  refine le_trans (Nat.mul_le_mul_left 1999 (Nat.mul_le_mul_left _ ?_)) check
  have sub : range (cut + 1) ⊆ range N := range_mono (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  exact sum_le_sum fun n hn => sum_le_sum fun e he =>
    fields n (Nat.le_of_lt_succ (mem_range.mp hn)) e (Nat.le_of_lt_succ (mem_range.mp he))

theorem matrix_check_of_field (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (w : Window) (h : Bool)
    (width g M m : ℕ) (c : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (hg : g < width) (hm : m < M)
    (zero : ∀ i, 45 ≤ i → c i = 0)
    (safe : ∀ r, _root_.Uniform2754.LightKronecker.conv c (fieldDigits 45 M a) r < 2^g)
    (fields : ∀ n ≤ min 8 q, ∀ e ≤ n,
      matrixCharge q next digit w h n e * coeff w n e ≤
        c (44-(n*(n+1)/2+e)) * a m (n*(n+1)/2+e))
    (check : 1999 * ((den u b / 4096)^q *
      (((_root_.Alias29.Radix.encode (2^width) 45 c *
         _root_.Alias29.Radix.encode (2^width) (45*M) (fieldDigits 45 M a)) >>>
        (width*44)) / (2^(45*width))^m % 2^g)) ≤
      2^32 * S^(w.x+w.y) * (2000 * budget u b q p h w)) :
    1999 * ((den u b / 4096)^q * (∑ n ∈ range (min 8 q + 1), ∑ e ∈ range (n+1),
      matrixCharge q next digit w h n e * coeff w n e)) ≤
      2^32 * S^(w.x+w.y) * (2000 * budget u b q p h w) :=
  matrix_check_of_field_at u b q (min 8 q) 9 45 (by omega) rfl (by decide)
    p next digit coeff w h width g M m c a hg hm zero safe fields check

#print axioms matrix_check_of_field

/-- The arrival calculation only observes k+x, y, z and the last
two tags. Keep a single representative for every such profile. -/
def profileRep (w : Window) : Window :=
  ⟨w.k+w.x, 0, w.y, w.z, 0, w.ty, w.tz⟩

theorem grid_rep (u b q : ℕ) (w : Window) :
    arrivalGrid u b q (profileRep w) = arrivalGrid u b q w := by
  have eq : Paired.Duty.RefinedGate.ArrivalExpansion.groups (profileRep w) u b q =
      Paired.Duty.RefinedGate.ArrivalExpansion.groups w u b q := by
    have free : q-(profileRep w).k-(profileRep w).x = q-w.k-w.x := by
      change q-(w.k+w.x)-0 = q-w.k-w.x
      omega
    unfold Paired.Duty.RefinedGate.ArrivalExpansion.groups
    rw [free] <;> rfl
  unfold arrivalGrid
  rw [eq]

theorem profile_of_representatives (u b q : ℕ) (coeff : Window → ℕ → ℕ → ℕ)
    (same : ∀ w, domain q w → coeff (profileRep w) = coeff w)
    (checks : ∀ w, domain q w → w.x = 0 → profileCheck u b q coeff w = true) :
    ProfileSource u b q coeff := by
  apply profile_of_windows
  intro w hw
  have validRep : domain q (profileRep w) := by
    obtain ⟨size, _, ty, tz, _, hy, hz⟩ := hw
    exact ⟨size, show (0:ℕ) < 4 by decide, ty, tz, fun _ => rfl, hy, hz⟩
  have chk := checks (profileRep w) validRep rfl
  have size : q-(profileRep w).k-(profileRep w).x = q-w.k-w.x := by
    simp only [profileRep, Nat.sub_zero, Nat.sub_sub, Nat.add_assoc]
  simpa only [profileCheck, grid_rep, same w hw, size] using chk

#print axioms profile_of_representatives

/-- A shard fixes combined occupancy k and varies only y, z and
their valid tags. Zero counts have just one admissible tag. -/
def profileBatch (u b q : ℕ) (coeff : Window → ℕ → ℕ → ℕ) (k : ℕ) : Bool :=
  (List.range (q-k+1)).all fun y =>
    (List.range (q-k-y+1)).all fun z =>
      (List.range (if y = 0 then 1 else 4)).all fun ty =>
        (List.range (if z = 0 then 1 else 4)).all fun tz =>
          profileCheck u b q coeff ⟨k, 0, y, z, 0, ty, tz⟩

theorem profile_of_batches (u b q : ℕ) (coeff : Window → ℕ → ℕ → ℕ)
    (same : ∀ w, domain q w → coeff (profileRep w) = coeff w)
    (checks : ∀ k ≤ q, profileBatch u b q coeff k = true) :
    ProfileSource u b q coeff := by
  apply profile_of_representatives u b q coeff same
  rintro ⟨k,x,y,z,tx,ty,tz⟩ hw hx
  simp only [domain, Reuse.Later.valid] at hw
  change x = 0 at hx
  subst x
  have htx : tx = 0 := by omega
  subst tx
  have test := checks k (by omega)
  simp only [profileBatch, List.all_eq_true, List.mem_range] at test
  exact test y (by omega) z (by omega) ty (by split <;> omega) tz (by split <;> omega)

#print axioms profile_of_batches

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
