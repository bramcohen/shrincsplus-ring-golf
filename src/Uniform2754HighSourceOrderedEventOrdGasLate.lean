import Uniform2754HighSourceOrderedEventOrdGasFamilies

/-! From local emission budgets to the late restricted remainder.
The cutoff is 10+n, so the last date in the middle is 9+n.
No numerical orphan bound or tail allowance is assumed implicitly. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace RunChain
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℚ} {r F a b : ℕ → ℚ} {roots : ℕ → Slice} {N n : ℕ}

/-- A local root certificate whose initial budget is at most J. -/
def Pays (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Slice) (a b : ℕ → ℚ)
    {N : ℕ} (Q : Family N) (J : ℝ) : Prop :=
  ∃ V, SplitBound q r F roots a b (pinsOf 0 Q) N V ∧ V 0 (pinsOf 0 Q) ≤ J

theorem Pays.bound {Q : Family N} {J : ℝ} (hp : Pays q r F roots a b Q J)
    (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ((Rcrec2 q r F roots a b (pinsOf 0 Q) N N 0 (pinsOf 0 Q) : ℚ):ℝ) ≤ J := by
  obtain ⟨V,hv,h⟩ := hp
  exact (hv.le hr ha hb N 0 (by omega) _ (Subset.refl _)).trans h

/-- We can verify payment per emission date and per arrival date.
The pin budgets may depend on the entire family, not just one pin. -/
theorem pays_of_prices (D : Schedule) {Q : Family N}
    (hl : LateQ Q) (ht : TailEmpty (10+n) Q) {C : ℝ}
    (G : ℕ → ℝ) (v w : ℕ → Pin → ℝ)
    (hg : ∀ t, 0 ≤ G t) (hv : ∀ t p, 0 ≤ v t p) (hw : ∀ t p, 0 ≤ w t p)
    (hterm : 1 ≤ G N) (hstart : G 0 ≤ C)
    (hlocal : ∀ t < N, ∀ A ⊆ pinsOf 0 Q, emission q r F roots a b (pinsOf 0 Q) N t A *
      G (t+1) ≤ G t * ∏ p ∈ A, w t p)
    (hcarry : ∀ t < N, ∀ p ∈ pinsOf 0 Q, w t p + v (t+1) p ≤ v t p)
    (hd : ∀ i < n, ∏ x ∈ readDay Q (10+i), v 0 (10+i,x) ≤
      D.edge (10+i) (readDay Q (9+i)) (readDay Q (10+i))) :
    Pays q r F roots a b Q (C * D.mass (readDay Q) n 9 ∅) := by
  refine ⟨_,split_of_prices G v w hg hv hw hterm hlocal hcarry,?_⟩
  exact mul_le_mul hstart (prod_le_mass D hl ht (v 0) (hv 0) hd)
    (prod_nonneg fun p _ => hv _ p) ((hg 0).trans hstart)

/-- Sum the weighted bounds for all nonempty paired histories before the cutoff. -/
theorem woMid2_le (D : Schedule) (hr : RatesOK q r F)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) {C : ℝ} (hC : 0 ≤ C)
    (hk : 1 ≤ D.kap (9+n)) (hsteps : ∀ i, 9 < i → i < 9+n → D.Step i)
    (hp : ∀ Q ∈ middle roots N n, Pays q r F roots a b Q (C * D.mass (readDay Q) n 9 ∅)) :
    ((woMid2 q r F roots a b N (10+n) : ℚ):ℝ) ≤ C * (D.normalizer n 9 - 1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (middle_le D roots N n hk hsteps) hC)
  unfold woMid2
  rw [Rat.cast_sum,mul_sum]
  exact sum_le_sum fun Q h => (hp Q h).bound hr ha hb

def tail (roots : ℕ → Slice) (N T : ℕ) := (late roots N).filter (fun Q => ¬ TailEmpty T Q)

/-- Independent local certificates for histories that reach the tail. -/
theorem woTail2_le (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    {T : ℕ} (J : Family N → ℝ) (hp : ∀ Q ∈ tail roots N T, Pays q r F roots a b Q (J Q)) :
    ((woTail2 q r F roots a b N T : ℚ):ℝ) ≤ ∑ Q ∈ tail roots N T, J Q := by
  unfold woTail2
  rw [Rat.cast_sum]
  exact sum_le_sum fun Q h => (hp Q h).bound hr ha hb

theorem woLate2_le (D : Schedule) (hr : RatesOK q r F)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) {C : ℝ} (hC : 0 ≤ C)
    (hk : 1 ≤ D.kap (9+n)) (hsteps : ∀ i, 9 < i → i < 9+n → D.Step i)
    (hp : ∀ Q ∈ middle roots N n, Pays q r F roots a b Q (C * D.mass (readDay Q) n 9 ∅))
    {L : ℝ} (htail : ((woTail2 q r F roots a b N (10+n) : ℚ):ℝ) ≤ L)
    {limit : ℚ} (hfit : C * (D.normalizer n 9 - 1) + L ≤ (limit:ℝ)) :
    woLate2 q r F roots a b N ≤ limit := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [woLate2_split q r F roots a b N (10+n), Rat.cast_add]
  exact (add_le_add (woMid2_le D hr ha hb hC hk hsteps hp) htail).trans hfit

/-- With no pins after the cutoff the tail cost is exactly zero. -/
theorem woLate2_le_terminal (D : Schedule) (hr : RatesOK q r F)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) {C : ℝ} (hC : 0 ≤ C)
    (hk : 1 ≤ D.kap (9+n)) (hsteps : ∀ i, 9 < i → i < 9+n → D.Step i)
    (hp : ∀ Q ∈ middle roots N n, Pays q r F roots a b Q (C * D.mass (readDay Q) n 9 ∅))
    (hN : N < 10+n) {limit : ℚ} (hfit : C * (D.normalizer n 9 - 1) ≤ (limit:ℝ)) :
    woLate2 q r F roots a b N ≤ limit := by
  apply woLate2_le D hr ha hb hC hk hsteps hp (L := 0)
  · rw [woTail2_eq_zero_of_lt q r F roots a b hN,Rat.cast_zero]
  · simpa only [add_zero] using hfit

#print axioms pays_of_prices
#print axioms woMid2_le
#print axioms woTail2_le
#print axioms woLate2_le
#print axioms woLate2_le_terminal
end
end RunChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
