import Uniform2752RetainSelection
import Uniform2752RetainDeleteAll

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain PhysicalSum.ChainRim.PackedRow
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- F receives the activation count, assignment degree, and total selected
    from the age-one group. The assignment divisor is charged separately. -/
def later (xs ys : List ℕ) (F : ℕ → ℕ → ℕ → ℚ) : ℚ :=
  Uniform2752.Retain.pick ys (fun y u => Uniform2752.Retain.pick xs (fun z t => Uniform2752.Retain.pick y (fun _ j => Uniform2752.Retain.pick z (fun _ k =>
    F (t+u) (k+j) (u+j) / 2048^(k+j)))))

theorem later_sum {α : Type} (xs ys : List ℕ) (s : Finset α)
    (F : α → ℕ → ℕ → ℕ → ℚ) :
    later xs ys (fun b p a => ∑ v ∈ s, F v b p a) =
      ∑ v ∈ s, later xs ys (F v) := by
  simp only [later, sum_div, pick_sum]

theorem later_mul (xs ys : List ℕ) (r : ℚ) (F : ℕ → ℕ → ℕ → ℚ) :
    later xs ys (fun b p a => r * F b p a) = r * later xs ys F := by
  simp only [later, mul_div_assoc, pick_mul]

def remaining (N u m v h : ℕ) (both : Bool) :=
  let y := min N (if both then u+v else u)
  (y, min y (if both then m+h else m))

def post (i f g m v h w : ℕ) (both : Bool)
    (F : ℕ → ℕ → ℕ → ℚ) (u r z l e : ℕ) : ℚ :=
  let N := g-z+(v+w-e)
  let counts := remaining N (g-z) (m-l) v h both
  Assignment.aggregate (five (i-u+N) (i-u) (f-r) counts.1 counts.2)
    (fun p j => F (u+z+e) p (u+j))

/-- The step-eight scan with its two-minimum terminal can be paid from
    an ordinary two-pick continuation on the actual remaining lists. -/
theorem later_bound {i f g m v h w : ℕ} (hi : f ≤ i) (hg : m ≤ g) (hv : h ≤ v)
    (total : g+v+w ≤ 28) (marks : m+h ≤ 2)
    (ok : ∀ n ≤ 28, Delete.check n = true) (both : Bool)
    (F : ℕ → ℕ → ℕ → ℚ) (hf : ∀ b p a, 0 ≤ F b p a) :
    (dualScan i f fun u r => dualScan g m fun z l =>
      scan (v+w) (Cohorts.unit (v+w) 1) (post i f g m v h w both F u r z l)) ≤
    later (stock g m v h w) (band i f) F := by
  unfold later
  rw [pick_band hi]
  apply dual_le hi
  intro u r hu hr fr ru
  unfold stock
  rw [pick_append, pick_band hg]
  apply dual_le hg
  intro z l hz hl ml lz
  apply free_le hv
  intro x hx y hy e he
  let N := g-z+(v+w-(x+y+e))
  have hn : N ≤ 28 := by unfold N; omega
  have size : i-u+N-(i-u) = N := by omega
  have rem : i-u+N-(i-u) = g-z+(v-(x+y))+(w-e) := by unfold N; omega
  have le := transfer_five fr ml hv hx hy (by omega) (by omega) rem
    (by omega) (ok _ (by omega)) both
    (fun p j => F (u+z+(x+y+e)) p (u+j)) (fun p j => hf ..)
  unfold post remaining
  rw [size] at le
  have activ : z+(x+y+e)+u = u+z+(x+y+e) := by omega
  simp only [stock, activ, N] at le ⊢
  refine le.trans (le_of_eq ?_)
  apply congrArg (fun t : ℚ => (4^x*2^y : ℚ) * t)
  apply congrArg (Uniform2752.Retain.pick _)
  funext _ j
  apply congrArg (Uniform2752.Retain.pick _)
  funext _ k
  rw [Nat.add_comm j k]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open PhysicalSum.ChainRim.PackedRow
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem peak_nn (f : ℕ → ℚ) (n : ℕ) : 0 ≤ peak f n := by
  induction n with
  | zero => exact le_max_left ..
  | succ n ih => exact ih.trans (le_max_left ..)

theorem le_peak (f : ℕ → ℚ) {i n : ℕ} (h : i ≤ n) : f i ≤ peak f n := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    rw [e, peak]
    exact le_max_right ..
  | succ n ih =>
    by_cases e : i=n+1
    · rw [e, peak]
      exact le_max_right ..
    exact (ih (by omega)).trans (le_max_left ..)

def lastPay (q : ℕ) (d : Fin 4) (m : Mask) (D : EndCharges)
    (K j i b p a : ℕ) : ℚ :=
  if b < 26 then
    ∑ v : Mask, ∑ c ∈ range (j+b+1),
      peak (fun t => D v j b t c) b * response q d m v K j b c p (i-a)
  else 0

theorem lastPay_nn (q : ℕ) (d : Fin 4) (m : Mask) (D : EndCharges)
    (K j i b p a : ℕ) : 0 ≤ lastPay q d m D K j i b p a := by
  unfold lastPay
  split
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (peak_nn ..) (le_max_left ..)
  exact le_rfl

theorem later_zero (xs ys : List ℕ) : later xs ys (fun _ _ _ => 0) = 0 := by
  simpa using later_mul xs ys 0 (fun _ _ _ => 0)

theorem bill_split (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n i : ℕ) (xs ys : List ℕ) :
    later xs ys (fun b p a => bill q d m A D k n b p (i-a)) =
      if n < 26 then
        ∑ j ∈ range (k+n+1),
          peak (fun t => A 7 m k n t j false + A 7 m k n t j true) n *
          later xs ys (lastPay q d m D (k+n) j i)
      else 0 := by
  by_cases hn : n < 26
  · rw [if_pos hn]
    let F (j b p a : ℕ) := peak (fun t => A 7 m k n t j false + A 7 m k n t j true) n *
      lastPay q d m D (k+n) j i b p a
    have eq : (fun b p a => bill q d m A D k n b p (i-a)) =
        fun b p a => ∑ j ∈ range (k+n+1), F j b p a := by
      funext b p a
      by_cases hb : b < 26 <;> simp [F, bill, lastPay, hn, hb]
    rw [eq, later_sum]
    exact sum_congr rfl fun j _ => later_mul _ _ _ _
  simp [hn, bill, later_zero]

theorem after_nn (xs ys : List ℕ) (F : ℕ → ℕ → ℕ → ℚ) (hf : ∀ b p a, 0 ≤ F b p a) :
    0 ≤ later xs ys F := by
  have aux (zs : List ℕ) (g : List ℕ → ℕ → ℚ) (h : ∀ z i, 0 ≤ g z i) :
      0 ≤ Uniform2752.Retain.pick zs g := by
    induction zs generalizing g with
    | nil => exact h [] 0
    | cons z zs ih =>
      rw [Uniform2752.Retain.pick]
      exact add_nonneg (ih _ (fun y n => h _ _))
        (mul_nonneg (Nat.cast_nonneg _) (ih _ (fun y n => h _ _)))
  exact aux _ _ (fun _ _ => aux _ _ (fun _ _ => aux _ _ (fun _ _ => aux _ _
    (fun _ _ => div_nonneg (hf ..) (by positivity)))))

theorem stock_suffix (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges)
    {s : Marked} (hs : Sound s q) (m : Mask) :
    suffixChoices q d A D s m =
    Uniform2752.Retain.pick (stock s.base.two s.two s.base.three s.three (q-s.base.size))
      (fun xs n => later xs (band s.base.one s.one)
        (fun b p a => bill q d m A D s.base.lit n b p (s.base.one-a))) := by
  let X := stock s.base.two s.two s.base.three s.three (q-s.base.size)
  let Y := band s.base.one s.one
  let f (n b p a : ℕ) := bill q d m A D s.base.lit n b p (s.base.one-a) / 2048^p
  have perm := stock_perm hs.2.2.1 hs.2.2.2.1 (q-s.base.size)
  have sz : s.base.two+s.base.three+(q-s.base.size) = q-s.base.lit-s.base.one := by
    have h := hs.1
    unfold Counts.size at *
    omega
  rw [sz] at perm
  dsimp only [suffixChoices]
  rw [← band_rates hs.2.1]
  refine (Uniform2752.Retain.three _ Y f).trans ?_
  rw [← pick_perm perm]
  exact (Uniform2752.Retain.three X Y f).symm

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open PhysicalSum.ChainRim.PackedRow
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

theorem aggregate_zero (cs : List Assignment.Block) :
    Assignment.aggregate cs (fun _ _ => 0) = 0 := by
  have e := PhysicalSum.ChainRim.aggregateMul cs 0 (fun _ _ => 0)
  simpa using e

theorem charge_bound (q : ℕ) (d : Fin 4) (m : Mask) (D : EndCharges)
    (K j i b u : ℕ) (hu : u ≤ b) (cs : List Assignment.Block) (T : Mask → ℕ → ℚ)
    (cell : b < 26 → ∀ v, ∀ c ≤ j+b, max 0 (T v c) ≤ Assignment.aggregate cs
      (fun p hit => response q d m v K j b c p (i-u-hit))) :
    (∑ v : Mask, if b < 26 then ∑ c ∈ range (j+b+1),
      D v j b u c * max 0 (T v c) else 0) ≤
    Assignment.aggregate cs (fun p hit => lastPay q d m D K j i b p (u+hit)) := by
  by_cases hb : b < 26
  · simp only [lastPay, if_pos hb, ← PhysicalSum.ChainRim.aggregateSum,
      PhysicalSum.ChainRim.aggregateMul]
    apply sum_le_sum
    intro v _
    apply sum_le_sum
    intro c hc
    simp only [← Nat.sub_sub]
    exact mul_le_mul (le_peak (fun t => D v j b t c) hu) (cell hb v c (Nat.lt_succ_iff.mp (mem_range.mp hc)))
      (le_max_left ..) (peak_nn ..)
  simp [lastPay, hb, aggregate_zero]

theorem close_le {q : ℕ} {d : Fin 4} {Y : Offset.WordPrice}
    (hq : q ≤ 28) (cells : CellBound q d Y)
    (ok : ∀ k ≤ 28, Delete.check k = true)
    {s : Marked} (hs : Sound s q) {m : Mask} (hm : m ∈ first d)
    (D : EndCharges) (width : ℕ) (rate : current width 8 = 1)
    (j t r y x e tag : ℕ)
    (ht : t ≤ s.base.two) (hr : s.two-r ≤ s.base.two-t)
    (hy : y ≤ s.base.three) (hx : s.three-x ≤ s.base.three-y)
    (he : e ≤ q-s.base.size)
    (hn : t+y+e < 26) (hj : j ≤ s.base.lit+(t+y+e))
    (hz : tag ≤ 1) (hz' : j = s.base.lit+(t+y+e) → tag = 0) :
    let n := t+y+e
    close width 26 q D (s.step j n t r tag) (Y s m j n t r y x tag) ≤
      later (stock (s.base.two-t) (s.two-r) (s.base.three-y) (s.three-x) (q-s.base.size-e))
        (band s.base.one s.one) (lastPay q d m D (s.base.lit+n) j s.base.one) := by
  let n := t+y+e
  let T := s.step j n t r tag
  let F := q-s.base.size-e
  have free : q-T.base.size = s.base.three-y+F := by
    have h := hs.1
    simp only [F, T, n, Marked.step, Counts.advance, Counts.size] at *
    omega
  have total : s.base.two-t+(s.base.three-y)+F ≤ 28 := by
    have h := hs.1
    simp only [F, Counts.size] at *
    omega
  have marks : s.two-r+(s.three-x) ≤ 2 := by
    have h := hs.2.2.2.2
    omega
  dsimp only
  refine le_trans ?_ (later_bound hs.2.1 hr hx total marks ok (decide (d.val ≤ 1))
    _ (fun b p a => lastPay_nn ..))
  unfold close lastStep
  rw [rate, planSum]
  unfold Offset.planned
  rw [free]
  apply dual_le hs.2.1
  intro u w hu hw fw wu
  apply dual_le hr
  intro z h hz1 hz2 hz3 hz4
  apply scan_le _ _ (by norm_num)
  intro a ha
  let b := u+z+a
  have bound : s.base.lit+n+b ≤ q := by
    have hq' := hs.1
    simp only [n, b, F, Counts.size] at *
    omega
  have room : q-(s.base.lit+n+b) = s.base.one-u+(s.base.two-t-z+(s.base.three-y+F-a)) := by
    have hq' := hs.1
    simp only [n, b, F, Counts.size] at *
    omega
  unfold post
  refine charge_bound q d m D (s.base.lit+n) j s.base.one b u
    (by unfold b; omega) _ (fun v c => Y s m j n t r y x tag v c b u w z h) ?_
  intro hb v c hc
  have result := cells s hs m hm j n t r y x tag hn hj hz hz' v c b u w z h
    hb hc bound hu fw (by rw [room]; omega)
  simp only [PhysicalSum.ChainRim.PackedRow.Adjusted.terminal, Marked.step, Counts.advance,
    room, Nat.add_sub_cancel_left, oldBound, remaining, decide_eq_true_eq] at result ⊢
  exact result

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Tight.Bulk.Joint2752 (jointTable zRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 65536

theorem both_charges (a b c d w p : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hc : c ≤ w) (hd : b ≠ 0 → d ≤ w) (hp : a+b ≤ p) : a*c+b*d ≤ p*w := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hw)
  rw [add_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left hc ha)
  by_cases h : b=0
  · simp [h]
  exact mul_le_mul_of_nonneg_left (hd h) hb

theorem pooled_le {u q : ℕ} {d : Fin 4} {Y : Offset.WordPrice}
    {A : PairCharges} {D : EndCharges}
    (hq : q ≤ 28) (cells : CellBound q d Y)
    (ok : ∀ k ≤ 28, Delete.check k = true)
    (ac : Accounts u q A D)
    (seven : current u 7 = 1) (eight : current u 8 = 1)
    {s : Marked} (hs : Sound s q) :
    pooled u 26 q d A D s Y ≤ grouped q d A D s := by
  rw [grouped_eq]
  unfold pooled
  apply sum_le_sum
  intro m hm
  rw [stock_suffix q d A D hs, stock_split hs.2.2.1 hs.2.2.2.1]
  unfold pairedStep Offset.planned
  rw [seven]
  apply dual_le hs.2.2.1
  intro t r ht hr rem rt
  apply dual_le hs.2.2.2.1
  intro y x hy hx left xy
  apply scan_le _ _ (by norm_num)
  intro e he
  rw [bill_split]
  by_cases hn : t+y+e < 26
  · simp only [if_pos hn]
    apply sum_le_sum
    intro j hj
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have room : s.base.lit+(t+y+e) ≤ q := by
      have h := hs.1
      unfold Counts.size at h he
      omega
    have nn (z : Bool) : 0 ≤ A 7 m s.base.lit (t+y+e) t j z :=
      (le_max_left ..).trans (ac.safe 7 (by decide) m _ _ _ (by omega) room _ hj' z)
    refine both_charges _ _ _ _ _ _ (nn false) (nn true) ?_ ?_ ?_ ?_
    · exact after_nn _ _ _ (fun b p a => lastPay_nn ..)
    · exact close_le hq cells ok hs hm D u eight j t r y x e 0 ht rem hy left he
        hn hj' (by decide) (fun _ => rfl)
    · intro ne
      exact close_le hq cells ok hs hm D u eight j t r y x e 1 ht rem hy left he
        hn hj' le_rfl (fun eq => (ne (by rw [eq, ac.stop])).elim)
    exact le_peak (fun z => A 7 m s.base.lit (t+y+e) z j false +
      A 7 m s.base.lit (t+y+e) z j true) (by omega : t ≤ t+y+e)
  simp only [if_neg hn, le_refl]

theorem installed (t : Fin 28)
    (cells : ∀ k d, CellBound (t.val+1) d (jointTable k (t.val+1) d))
    (ok : ∀ n ≤ 28, Delete.check n = true) : LastScans t := by
  intro k d s hs
  exact pooled_le (by omega) (cells k d) ok
    (ledger allRanks HistU16B8N1.checked (by positivity : 0 < 2^500)
      (Event.width k) (t.val+1) (by omega))
    (by fin_cases k <;> decide +kernel)
    (by fin_cases k <;> decide +kernel) hs

theorem joint_le (t : Fin 28) (lo : 3 ≤ t.val+1)
    (cells : ∀ k d, CellBound (t.val+1) d (jointTable k (t.val+1) d))
    (ok : ∀ n ≤ 28, Delete.check n = true) :
    zRow t ≤ groupedRow t :=
  row_le t lo (installed t cells ok)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Tight.Bulk.Joint2752 (jointTable zRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 65536

theorem joint_of_cells (t : Fin 28) (lo : 3 ≤ t.val+1)
    (cells : ∀ k d, CellBound (t.val+1) d (jointTable k (t.val+1) d)) :
    zRow t ≤ groupedRow t :=
  joint_le t lo cells Delete.checked_all

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
