import Uniform2754LateProductWeights
import Uniform2754ChainPrefixProofRewind

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed
open Paired.Forest.Single.Prefix.Mixed.Packed
open _root_.Alias29.Radix

def allFine (n : ℕ) : Coarse.Cuts := fun _ _ _ _ => n+1

def trimmed (u b n s : ℕ) (w : Window) (i j : Bool) (T : Mixed.Table) : Table :=
  fun a l => if w.k+a+l+w.x ≤ n then
    (fineSum u b n w i j T a l : ℚ) / denominator b (w.k+a+l) / s else 0

theorem scheduled_zero (xs : List Half) : schedule xs (fun _ _ => 0) = fun _ _ => 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have h : visit p (fun _ _ => 0) = fun _ _ => 0 := by funext a l; simp [visit]
    change schedule xs (visit p (fun _ _ => 0)) = _
    rw [h,ih]

theorem scheduled_mul (xs : List Half) (r : ℚ) (f : Table) :
    schedule xs (fun a l => r * f a l) = fun a l => r * schedule xs f a l := by
  induction xs generalizing f with
  | nil => rfl
  | cons p xs ih =>
    have h : visit p (fun a l => r * f a l) = fun a l => r * visit p f a l := by
      funext a l
      unfold visit
      ring
    change schedule xs (visit p (fun a l => r * f a l)) = fun a l => r * schedule xs (visit p f) a l
    rw [h,ih]

theorem full_eq {u b n s : ℕ} (hu : Width u) {w : Window}
    (hw : w.k+w.x+w.y+w.z ≤ n) (i j : Bool) (T : Page) :
    schedule (Fine.grid n u b w) (trimmed u b n s w i j T.detailed) 0 0 =
      ((low u b n w i j T.detailed (n+1) +
      high u b n w.k (w.x+w.y+w.z) i j T.pooled (n+1) : ℕ) : ℚ) / Packed.scale u b n s := by
  have hd := denPos hu b
  rw [Nat.cast_add,add_div,← lowEq _ _ _ _ _ _ _ _ _ hd hw,
    ← highEq _ _ _ _ _ _ _ _ _ _ hd (by omega)]
  have z := sameSchedule (Coarse.grid n u b w.k (w.x+w.y+w.z))
    (Coarse.fromCut (n+1) (Coarse.price u b n w.k (w.x+w.y+w.z) i j (unpackPool s T.pooled)))
    (fun _ _ => 0) 0 0 (by
      intro a l h
      rw [coarseSize _ _ _ _ _ (by omega)] at h
      exact if_pos (by omega))
  rw [z,scheduled_zero,add_zero]
  apply sameSchedule
  intro a l h
  rw [fineSize _ _ _ _ hw] at h
  unfold trimmed stopAt
  rw [if_pos (by omega), if_pos (by omega)]
  exact (fineEq _ _ _ _ _ _ _ _ _ _ (by omega)).symm


theorem round_up (x d s : ℕ) (hd : 0<d) (hs : 0<s) :
    (upward x d : ℚ) / s ≤ (x : ℚ) / (d*s) + 1/s := by
  have h : upward x d * d ≤ x+d := by
    unfold upward
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  have hh : (upward x d : ℚ) * d ≤ x+(d:ℚ) := by exact_mod_cast h
  rw [div_mul_eq_div_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← div_self (show (d:ℚ) ≠ 0 by positivity), ← add_div]
  exact (le_div_iff₀ (by positivity)).mpr hh

theorem step_le {u b n s : ℕ} (hu : Width u) (hs : 0<s) {w : Window}
    (hw : w.k+w.x+w.y+w.z ≤ n) (i j : Bool) (T : Page) :
    decode s (Packed.step u n (allFine n) b T).detailed i j w ≤
    schedule (Fine.grid n u b w) (trimmed u b n s w i j T.detailed) 0 0 + 1/s := by
  have hd := denPos hu b
  have hr := (Short2755.Primary.RootGame.Alias29.Paths.limits b).1
  have h : 0 < Packed.scale u b n 1 := by unfold Packed.scale denominator; positivity
  have eq : (Packed.scale u b n s : ℚ) = (Packed.scale u b n 1 : ℚ) * s := by
    simp [Packed.scale,mul_assoc]
  rw [full_eq hu hw i j T,eq]
  exact round_up _ _ _ h hs

#print axioms step_le
end Uniform2754.LateProduct

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed
open Paired.Forest.Single.Prefix.Mixed.Packed
open _root_.Alias29.Radix

open Finset
abbrev KernelRate := ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool → ℕ → ℕ → ℕ
abbrev Cost := Bool → ℕ → ℚ

structure KernelSpec (K : KernelRate) : Prop where
  subtotal_eq : ∀ {u b k e l : ℕ} (i : Bool), k+e+l ≤ 28 →
    ∀ F : Bool → ℕ → ℕ → ℕ,
      subtotal u b k (lane e l) i (fun d t s => F (pending d) t s) =
      ∑ o : Bool, ∑ t ∈ range 3, ∑ s ∈ range (k+e+l+1), K u b k e l i o t s * F o t s
  leaves : ∀ {u b k e l t s : ℕ} {i o : Bool}, k+e+l ≤ 28 → t < 3 → s ≤ k+e+l →
    K u b k e l i o t s ≠ 0 → t ≠ 0 → s < k+e+l

def upper (T : Mixed.Table) (o : Bool) (w : Window) :=
  max (T o false w) (T o true w)

theorem upper_bound (T : Mixed.Table) (o j : Bool) (w : Window) :
    T o j w ≤ upper T o w := by
  cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem fine_upper {K : KernelRate} (spec : KernelSpec K) (u b n : ℕ)
    (w : Window) (i j : Bool) (T : Mixed.Table) (e l : ℕ) (h : w.k+e+l ≤ 28) :
    fineSum u b n w i j T e l ≤ ∑ o : Bool, ∑ t ∈ range 3,
      ∑ s ∈ range (w.k+e+l+1), K u b w.k e l i o t s *
        upper T o (move w n (w.k+e+l) s t) := by
  let F := fun o t s => upper T o (move w n (w.k+e+l) s t)
  rw [← spec.subtotal_eq (u:=u) (b:=b) i h F]
  unfold fineSum subtotal
  refine sum_le_sum fun d _ => sum_le_sum fun s _ => ?_
  dsimp only [Mixed.marks,F]
  split
  · exact Nat.mul_le_mul_left _ (upper_bound _ _ _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (upper_bound _ _ _ _))
    (Nat.mul_le_mul_left _ (upper_bound _ _ _ _))

def post (d : Bank) (C : Cost) (o : Bool) (j t s : ℕ) :=
  C o s * (d.X^(j-s) * premium d.P t)

def contraction (K : KernelRate) (u b k : ℕ) (i : Bool) (d : Bank) (C : Cost) : Table :=
  fun e l => (∑ o : Bool, ∑ t ∈ range 3, ∑ s ∈ range (k+e+l+1),
    (K u b k e l i o t s : ℚ) * post d C o (k+e+l) t s) / denominator b (k+e+l)

def Dominated (n S : ℕ) (d : Bank) (C : Cost) (T : Mixed.Table) :=
  ∀ i j w, Valid n w → decode S T i j w ≤ C i w.k * weight d w

theorem post_le {K : KernelRate} (spec : KernelSpec K) {u b n S e l s t : ℕ}
    {w : Window} {d : Bank} {C : Cost} {T : Mixed.Table} {i o : Bool}
    (hd : d.valid) (hc : ∀ o s, 0 ≤ C o s) (ih : Dominated n S d C T)
    (hw : Valid n w) (hn : n ≤ 28) (hj : w.k+e+l+w.x ≤ n)
    (ht : t < 3) (hs : s < w.k+e+l+1) :
    (K u b w.k e l i o t s : ℚ) *
      ((upper T o (move w n (w.k+e+l) s t) : ℚ) / S) ≤
    (K u b w.k e l i o t s : ℚ) * post d C o (w.k+e+l) t s * carry d w := by
  by_cases h : K u b w.k e l i o t s = 0
  · simp [h]
  have ok := valid_move hw hj (show s ≤ w.k+e+l by omega)
    (spec.leaves (by omega) ht (by omega) h)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold post
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_move hd n (w.k+e+l) s t w) (hc o s))
  unfold upper
  rcases le_total (T o false (move w n (w.k+e+l) s t)) (T o true (move w n (w.k+e+l) s t)) with h' | h'
  · rw [max_eq_right h']
    exact ih o true _ ok
  · rw [max_eq_left h']
    exact ih o false _ ok

theorem contraction_le {K : KernelRate} (spec : KernelSpec K) {u b n S : ℕ}
    {w : Window} {d : Bank} {C : Cost} {T : Mixed.Table} (i j : Bool)
    (hd : d.valid) (hc : ∀ o s, 0 ≤ C o s) (ih : Dominated n S d C T)
    (hw : Valid n w) (hn : n ≤ 28) (e l : ℕ) (hj : w.k+e+l+w.x ≤ n) :
    trimmed u b n S w i j T e l ≤ contraction K u b w.k i d C e l * carry d w := by
  unfold trimmed contraction
  rw [if_pos hj]
  refine le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (fine_upper spec u b n w i j T e l
      (by omega))) (by positivity)) (by positivity)) ?_
  rw [div_right_comm,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Nat.cast_sum,Nat.cast_mul,sum_div,sum_mul,mul_div_assoc]
  refine sum_le_sum fun o _ => sum_le_sum fun t ht => sum_le_sum fun s hs => ?_
  exact post_le spec hd hc ih hw hn hj (mem_range.mp ht) (mem_range.mp hs)

#print axioms contraction_le
end Uniform2754.LateProduct

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed
open Paired.Forest.Single.Prefix.Mixed.Packed
open _root_.Alias29.Radix


def Certified (n u b : ℕ) (r : Ratios) (f : Table) (cap : ℚ) :=
  ∃ W, Rows (ordinary r u b) n f W ∧ Ends (specials r) n W cap

theorem scheduled_bound {n u b : ℕ} {r : Ratios} {w : Window} {g f : Table}
    {cap D A : ℚ} (hr : r.safe) (hw : Valid n w) (hD : 0 < D)
    (ha : 0 ≤ A) (heq : A * charge r w = D)
    (cert : Certified (n-w.k) u b r f cap)
    (hle : ∀ e l, e+l ≤ n-w.k → g e l ≤ f e l * D) :
    schedule (Fine.grid n u b w) g 0 0 ≤ A * cap := by
  obtain ⟨W,rows,last⟩ := cert
  let t := fun e l => g e l / D
  have eq : g = fun e l => D * t e l := by
    funext e l
    exact (mul_div_cancel₀ _ hD.ne').symm
  have start : Under (n-w.k) t (W 0) := fun e l h =>
    ((div_le_iff₀ hD).mpr (hle e l h)).trans (rows.start e l h)
  have upper := batch_bound hr hw.2.2 hw.1 ⟨start,rows.next⟩ last
  rw [eq,scheduled_mul]
  exact (show D * schedule (Fine.grid n u b w) t 0 0 =
      A * (charge r w * schedule (Fine.grid n u b w) t 0 0) by
      rw [← mul_assoc,heq]).le.trans (mul_le_mul_of_nonneg_left upper ha)

def Bank.large (a : Bank) :=
  1 ≤ a.X ∧ 1 ≤ a.Y ∧ 1 ≤ a.Z ∧ 1 ≤ a.P ∧ 1 ≤ a.Q ∧ 1 ≤ a.R

theorem Bank.large.valid {a : Bank} (h : a.large) : a.valid := by
  obtain ⟨x,y,z,p,q,r⟩ := h
  exact ⟨zero_lt_one.trans_le x,zero_lt_one.trans_le y,z,
    zero_lt_one.trans_le p,zero_lt_one.trans_le q,r⟩

theorem weight_large {a : Bank} (h : a.large) (w : Window) : 1 ≤ weight a w := by
  obtain ⟨x,y,z,p,q,r⟩ := h
  have prem {v : ℚ} (hv : 1 ≤ v) (t : ℕ) : 1 ≤ premium v t := by
    unfold premium
    split <;> first | assumption | exact le_rfl
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ x) (prem p _))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ y) (prem q _)))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ z) (prem r _))

theorem carry_pos {d : Bank} (hd : d.valid) (w : Window) : 0 < carry d w := by
  obtain ⟨_,hy,hz,_,hq,hr⟩ := hd
  have := premium_pos hq w.tx
  have := premium_pos (zero_lt_one.trans_le hr) w.ty
  unfold carry
  positivity

theorem ordinary_bound {K : KernelRate} (spec : KernelSpec K)
    {n u b S : ℕ} {a d : Bank} {C : Cost} {T : Page}
    (hu : Width u) (hn : n ≤ 28) (hs : 0 < S)
    (ha : a.large) (hd : d.valid) (link : a.P = d.Q)
    (hc : ∀ o s, 0 ≤ C o s) (ih : Dominated n S d C T.detailed)
    {i j : Bool} {w : Window} (hw : Valid n w)
    {cap : ℚ} (cert : Certified (n-w.k) u b (ratio a d)
      (contraction K u b w.k i d C) cap) :
    decode S (Packed.step u n (allFine n) b T).detailed i j w ≤
      (cap + 1/S) * weight a w := by
  refine (step_le hu hs hw.1 i j T).trans ?_
  rw [mul_comm (cap+_),mul_add]
  refine add_le_add (scheduled_bound (ratio_safe ha.valid hd) hw (carry_pos hd w)
    (weight_pos ha.valid w).le (charge_eq ha.valid link w) cert ?_) ?_
  · intro e l h
    by_cases hj : w.k+e+l+w.x ≤ n
    · exact contraction_le spec i j hd hc ih hw hn e l hj
    rw [trimmed,if_neg hj]
    have pos (o : Bool) (s t j : ℕ) : 0 ≤ post d C o j t s :=
      mul_nonneg (hc o s) (mul_nonneg (pow_nonneg hd.1.le _)
        (premium_pos hd.2.2.2.1 t).le)
    refine mul_nonneg ?_ (carry_pos hd w).le
    unfold contraction
    exact div_nonneg (Finset.sum_nonneg fun o _ => Finset.sum_nonneg fun t _ =>
      Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (pos _ _ _ _)) (by positivity)
  · exact le_mul_of_one_le_left (by positivity) (weight_large ha w)

#print axioms ordinary_bound
end Uniform2754.LateProduct
