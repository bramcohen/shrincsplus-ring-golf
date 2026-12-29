import Uniform2752RetainStructure
import Uniform2752RetainTransfer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def suffixChoices (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    (s : Marked) (m : Mask) : ℚ :=
  let k := s.base.lit
  let i := s.base.one
  let xs := rates (q-k-i) (s.base.two+s.base.three) (s.two+s.three)
  let ys := rates i i s.one
  Uniform2752.Retain.pick xs (fun x n => Uniform2752.Retain.pick ys (fun y u => Uniform2752.Retain.pick x (fun z t =>
    Uniform2752.Retain.pick y (fun _ v => Uniform2752.Retain.pick z (fun _ w =>
      bill q d m A D k n (t+u) (w+v) (i-(u+v)) / 2048^(w+v))))))

theorem grouped_eq (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges) (s : Marked) :
    grouped q d A D s = ∑ m ∈ first d, suffixChoices q d A D s m := by
  unfold grouped
  apply sum_congr rfl
  intro m _
  unfold suffixChoices
  rw [three_eq _ _ (fun n b p a => bill q d m A D s.base.lit n b p
      (s.base.one-a) / 2048^p)]
  simp only [length_rates, mass_rates, mul_div_assoc]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def band (g m : ℕ) := List.replicate m 4 ++ List.replicate (g-m) 2

def stock (g m v h w : ℕ) :=
  band g m ++ (band v h ++ List.replicate w 1)

theorem pick_perm {xs ys : List ℕ} (h : List.Perm xs ys) (f : ℕ → ℚ) :
    Uniform2752.Retain.pick xs (fun _ i => f i) = Uniform2752.Retain.pick ys (fun _ i => f i) := by
  induction h generalizing f with
  | nil => rfl
  | cons u _ ih =>
    rw [Uniform2752.Retain.pick, Uniform2752.Retain.pick, ih f, ih (fun i => f (i+1))]
  | swap u v xs =>
    simp only [Uniform2752.Retain.pick]
    ring
  | trans _ _ ih ik => exact (ih f).trans (ik f)

theorem band_rates {g m : ℕ} (hm : m ≤ g) : band g m = rates g g m := by
  simp [rates, band, min_eq_right hm]

theorem stock_perm {g m v h : ℕ} (hm : m ≤ g) (hh : h ≤ v) (w : ℕ) :
    List.Perm (stock g m v h w) (rates (g+v+w) (g+v) (m+h)) := by
  have ha : min (g+v+w) (g+v) = g+v := by omega
  have hb : min (g+v) (m+h) = m+h := by omega
  simp only [rates, ha, hb, stock, band, show g+v+w-(g+v) = w by omega,
    show g+v-(m+h) = (g-m)+(v-h) by omega, List.replicate_add, List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc, ← List.append_assoc (List.replicate h 4)]
  exact List.Perm.append_right _ List.perm_append_comm

theorem pick_stock {g m v h : ℕ} (hm : m ≤ g) (hh : h ≤ v) (w : ℕ) (f : ℕ → ℚ) :
    Uniform2752.Retain.pick (stock g m v h w) (fun _ i => f i) =
    ∑ r ∈ range (g+v+w+1), (picks (g+v+w) (g+v) (m+h) r : ℚ) * f r := by
  rw [pick_perm (stock_perm hm hh w) f, pick_total]
  simp only [length_rates, mass_rates]

theorem pick_band {g m : ℕ} (_hm : m ≤ g) (f : List ℕ → ℕ → ℚ) :
    Uniform2752.Retain.pick (band g m) f =
    dualScan g m (fun i j => f (band (g-i) (m-j)) i) := by
  unfold dualScan scan Cohorts.unit band
  rw [pick_append, pick_replicate]
  apply sum_congr rfl
  intro j hj
  rw [pick_replicate]
  simp only [Nat.cast_ofNat]
  apply congrArg (fun t : ℚ => (m.choose j : ℚ) * 4^j * t)
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hj hi
  rw [show g-(j+i)-(m-j) = g-m-i by omega]

theorem pick_free (n : ℕ) (f : List ℕ → ℕ → ℚ) :
    Uniform2752.Retain.pick (List.replicate n 1) f =
    scan n (Cohorts.unit n 1) (fun i => f (List.replicate (n-i) 1) i) := by
  simp [pick_replicate, scan, Cohorts.unit]

theorem pick_band_total {g m : ℕ} (hm : m ≤ g) (f : ℕ → ℚ) :
    Uniform2752.Retain.pick (band g m) (fun _ i => f i) =
    ∑ r ∈ range (g+1), (picks g g m r : ℚ) * f r := by
  rw [band_rates hm, pick_total]
  simp only [length_rates, mass_rates]

theorem stock_split {g m v h : ℕ} (hm : m ≤ g) (hh : h ≤ v) (w : ℕ)
    (f : List ℕ → ℕ → ℚ) :
    Uniform2752.Retain.pick (stock g m v h w) f =
    dualScan g m fun i j => dualScan v h fun a b =>
      scan w (Cohorts.unit w 1) fun e =>
        f (stock (g-i) (m-j) (v-a) (h-b) (w-e)) (i+a+e) := by
  simp only [stock, pick_append, pick_band hm, pick_band hh, pick_free, Nat.add_assoc]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem free_three {v h : ℕ} (hh : h ≤ v) (w : ℕ) (F : ℕ → ℚ) :
    scan (v+w) (Cohorts.unit (v+w) 1) F =
    scan h (Cohorts.unit h 1) (fun x =>
      scan (v-h) (Cohorts.unit (v-h) 1) (fun y =>
        scan w (Cohorts.unit w 1) (fun e => F (x+y+e)))) := by
  have eq : List.replicate (v+w) 1 =
      List.replicate h 1 ++ (List.replicate (v-h) 1 ++ List.replicate w 1) := by
    rw [← List.replicate_add, ← List.replicate_add, show h+(v-h+w)=v+w by omega]
  rw [← pick_free (v+w) (fun _ i => F i), eq]
  simp only [pick_append, pick_free, Nat.add_assoc]

theorem free_le {v h : ℕ} (hh : h ≤ v) (w : ℕ) (F : ℕ → ℚ)
    (G : List ℕ → ℕ → ℚ)
    (pay : ∀ x ≤ h, ∀ y ≤ v-h, ∀ e ≤ w, F (x+y+e) ≤
      (4^x * 2^y : ℚ) * G (band (v-(x+y)) (h-x) ++ List.replicate (w-e) 1) (x+y+e)) :
    scan (v+w) (Cohorts.unit (v+w) 1) F ≤
    Uniform2752.Retain.pick (band v h ++ List.replicate w 1) G := by
  rw [free_three hh, pick_append, pick_band hh]
  simp only [dualScan, pick_free, scan, Cohorts.unit, one_pow, mul_one]
  apply sum_le_sum
  intro x hx
  apply le_trans (b := (h.choose x : ℚ) *
    ∑ y ∈ range (v-h+1), ((v-h).choose y : ℚ) *
      ∑ e ∈ range (w+1), (w.choose e : ℚ) * ((4^x * 2^y : ℚ) *
        G (band (v-(x+y)) (h-x) ++ List.replicate (w-e) 1) (x+y+e)))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro y hy
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (pay x (Nat.lt_succ_iff.mp (mem_range.mp hx))
      y (Nat.lt_succ_iff.mp (mem_range.mp hy)) e (Nat.lt_succ_iff.mp (mem_range.mp he)))
      (Nat.cast_nonneg _)
  apply le_of_eq
  simp only [mul_sum]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro e _
  ring

theorem scan_le (n : ℕ) (r : ℚ) (hr : 0 ≤ r) (f g : ℕ → ℚ)
    (h : ∀ i ≤ n, f i ≤ g i) :
    scan n (Cohorts.unit n r) f ≤ scan n (Cohorts.unit n r) g := by
  unfold scan Cohorts.unit
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (h i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (by positivity)

theorem dual_le {n m : ℕ} (hm : m ≤ n) (f g : ℕ → ℕ → ℚ)
    (h : ∀ i j, i ≤ n → j ≤ m → m-j ≤ n-i → j ≤ i → f i j ≤ g i j) :
    dualScan n m f ≤ dualScan n m g := by
  unfold dualScan
  apply scan_le _ _ (by norm_num)
  intro x hx
  apply scan_le _ _ (by norm_num)
  intro y hy
  exact h _ _ (by omega) hx (by omega) (by omega)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain PhysicalSum.ChainRim.PackedRow
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem pick_div (xs : List ℕ) (f : List ℕ → ℕ → ℚ) (w : ℚ) :
    Uniform2752.Retain.pick xs f / w = Uniform2752.Retain.pick xs (fun x i => f x i / w) := by
  simp only [div_eq_inv_mul, pick_mul]

def cellBlock (n u t : ℕ) : Assignment.Block := ⟨n, (u : ℚ)/2048, t⟩

theorem select_block (n u t : ℕ) (cs : List Assignment.Block) (f : Assignment.Eval) :
    Assignment.aggregate (cellBlock n u t :: cs) f =
    Uniform2752.Retain.pick (List.replicate n u) (fun _ i =>
      Assignment.aggregate cs (fun k l => f (i+k) (i*t+l)) / 2048^i) := by
  rw [pick_replicate, Assignment.aggregate, Assignment.category]
  unfold cellBlock
  apply sum_congr rfl
  intro i _
  change (n.choose i : ℚ) * (((u : ℚ) / 2048)^i * Assignment.aggregate cs
    (fun k l => f (i+k) (i*t+l))) = _
  simp only [div_eq_mul_inv, mul_pow, inv_pow]
  ring

theorem select_five {C a m Y M : ℕ} (_hm : m ≤ a) (hY : Y ≤ C-a) (hM : M ≤ Y)
    (f : Assignment.Eval) :
    Assignment.aggregate (five C a m Y M) f =
    Uniform2752.Retain.pick (band a m) (fun _ i =>
      Uniform2752.Retain.pick (rates (C-a) Y M) (fun _ j => f (i+j) i / 2048^(i+j))) := by
  change Assignment.aggregate [cellBlock m 4 1, cellBlock (a-m) 2 1, cellBlock M 4 0,
    cellBlock (Y-M) 2 0, cellBlock (C-a-Y) 1 0] f = _
  simp only [select_block, band, rates, min_eq_right hY, min_eq_right hM,
    pick_append, pick_div]
  simp only [Assignment.aggregate, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.add_assoc,
    pow_add, div_eq_mul_inv, mul_inv_rev]
  congr 1
  funext _ i
  congr 1
  funext _ j
  congr 1
  funext _ k
  congr 1
  funext _ l
  congr 1
  funext _ w
  ring

theorem select_five_sum {C a m Y M : ℕ} (hm : m ≤ a) (hY : Y ≤ C-a) (hM : M ≤ Y)
    (f : Assignment.Eval) :
    Assignment.aggregate (five C a m Y M) f =
    Uniform2752.Retain.pick (band a m) (fun _ i =>
      ∑ j ∈ range (C-a+1), (picks (C-a) Y M j : ℚ) * (f (i+j) i / 2048^(i+j))) := by
  rw [select_five hm hY hM]
  simp_rw [pick_total (rates (C-a) Y M), length_rates, mass_rates]

theorem picks_clip (n g m i : ℕ) :
    picks n (min n g) (min (min n g) m) i = picks n g m i := by
  simp only [picks, min_eq_right (min_le_left n g),
    min_eq_right (min_le_left (min n g) m)]

theorem pick_order (xs : List ℕ) (f g : List ℕ → ℕ → ℚ)
    (h : ∀ x i, f x i ≤ g x i) : Uniform2752.Retain.pick xs f ≤ Uniform2752.Retain.pick xs g := by
  induction xs generalizing f g with
  | nil => exact h [] 0
  | cons u xs ih =>
    rw [Uniform2752.Retain.pick, Uniform2752.Retain.pick]
    exact add_le_add (ih _ _ (fun x i => h (u :: x) i))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun x i => h x (i+1))) (Nat.cast_nonneg _))

/-- The old group in a five-block aggregate can be replaced by the
    actual remaining inventory if previous selections carry their rates. -/
theorem transfer_five {C a m u b v h x y w : ℕ} (hm : m ≤ a)
    (hu : b ≤ u) (hv : h ≤ v) (hx : x ≤ h) (hy : y ≤ v-h)
    (tot : u+v ≤ 28) (marks : b+h ≤ 2)
    (room : C-a = u+(v-(x+y))+w) (hn : C-a ≤ 28)
    (ok : Delete.check (C-a) = true) (both : Bool)
    (f : Assignment.Eval) (hf : ∀ i j, 0 ≤ f i j) :
    let G := if both then u+v else u
    let H := if both then b+h else b
    let Y := min (C-a) G
    Assignment.aggregate (five C a m Y (min Y H)) f ≤
    (4^x * 2^y : ℚ) * Uniform2752.Retain.pick (band a m) (fun _ i =>
      Uniform2752.Retain.pick (stock u b (v-(x+y)) (h-x) w) (fun _ j => f (i+j) i / 2048^(i+j))) := by
  dsimp only
  rw [select_five_sum hm (min_le_left ..) (min_le_left ..), ← pick_mul]
  apply pick_order
  intro _ i
  rw [pick_stock hu (by omega : h-x ≤ v-(x+y)), ← room, mul_sum]
  apply sum_le_sum
  intro j hj
  rw [picks_clip, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (hf ..) (by positivity))
  have e := transfer hn (Nat.lt_succ_iff.mp (mem_range.mp hj)) ok hu hv hx hy tot marks both
  exact_mod_cast e

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
