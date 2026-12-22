import Uniform2754OrderedGapRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

def localClip (n : ℕ) (w : Window) (cut : ℕ) (A : ℕ → ℕ → ℚ) (L : ℕ → ℚ) (x y : ℕ) :=
  clipped n (w.k+w.x) cut A (L (min n (recentCount w+(x+y)))) x y

theorem cover_local (hu : Width u) (hb : b < 11) (h : Describes b g w)
    {A : ℕ → ℕ → ℚ} {q : ℚ} {cut : ℕ} (X : Pick (Fin n) → ℚ)
    (e : ∀ p, X p = A (load p false) (load p true))
    (L : ℕ → ℚ) (pos : ∀ a, 0 ≤ L a)
    (tail : ∀ p, weight g u b p ≠ 0 → X p ≤
      16^(load p false + load p true) * L (min n (recentCount w+(load p false+load p true))))
    (r : packed u b n (summary b g) (localClip n w cut A L) ≤ q) :
    (∑ p,weight g u b p * X p) ≤ q := by
  refine le_trans ?_ ((tabulate hu hb h.reach _ ?_).trans r)
  · refine sum_le_sum fun p _ => ?_
    by_cases h0 : weight g u b p = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => rateNonneg ..)
    have m := capLoads h h0
    rw [localClip,clipped,if_neg (not_lt.mpr m)]
    split
    · exact (e p).le.trans (le_max_right ..)
    exact tail _ h0
  intro x y
  unfold localClip clipped
  split_ifs
  · exact le_rfl
  · exact le_max_left ..
  exact mul_nonneg (by positivity) (pos _)

/-- Keep a separate allowance for each upper bound on the number of recent
labels. A state may either use the full growth bound or expand a prefix
of its possible arrival degrees. -/
structure RecentEstimate (n u : ℕ) (b : Fin 11) (c : ℕ) (V : Summary → ℕ → ℚ)
    (Q : ℕ → Scalar) (L : ℕ → ℕ → ℚ) : Prop where
  pos : ∀ a t, 0 ≤ L a t
  mono : ∀ a, Monotone (L a)
  nn : ∀ s r, 0 ≤ V s r
  out : ∀ s w, FitsSummary n w s → ∀ r, V s r ≤ L b.val (min n (r+w.x+w.y+w.z))
  cap : ∀ a, a < b.val → ∀ i j w,
    0 ≤ Q (a+1) i j w ∧ Q (a+1) i j w ≤ L a (min n (recentCount w))
  last : ∀ i j w s, FitsSummary n w s → ∃ cut : ℕ,
    packed u b.val n s (localClip n w cut
      (shortCell u n b c (s.pop 0) i (V s)) (L b.val)) ≤ Q b.val i j w ∨
      growth n (L b.val) (recentCount w) ≤ Q b.val i j w
  next : ∀ a, a < b.val → ∀ i j w s, FitsSummary n w s → ∃ cut : ℕ,
    packed u a n s (localClip n w cut
      (fun x y => avg (fun r => wholeRow u a n w i j (Q (a+1)) r (counts x y))) (L a)) ≤ Q a i j w ∨
      growth n (L a) (recentCount w) ≤ Q a i j w

theorem RecentEstimate.toWord {b : Fin 11} {c : ℕ} {V : Summary → ℕ → ℚ} {Q : ℕ → Scalar}
    {L : ℕ → ℕ → ℚ} (h : RecentEstimate n u b c V Q L) (hu : Width u) (hi : n≤73) (hc : c<4) :
    WordCheck (n:=n) u b c (fun g => V (summary b.val g)) Q := by
  constructor
  · intro i j g w t
    obtain ⟨cut,payment|payment⟩ := h.last i j w _ (FitsSummary.ofDesc t)
    · unfold compressed
      have linear {A B : Type} [Fintype A] [Fintype B] (W : B → ℚ) (X : A → B → ℚ) :
          avg (fun a => ∑ r,W r*X a r) = ∑ r,W r * avg (fun a => X a r) := by
        unfold avg
        rw [sum_comm,sum_div]
        exact sum_congr rfl fun _ _ => by rw [←mul_sum,mul_div_assoc]
      rw [linear]
      refine cover_local hu b.isLt t _ ?_ (L b.val) (h.pos _) ?_ payment
      · intro p; rw [shortCell,countsLoad]; rfl
      intro p m
      have e := final_charge b hc hi m t i V (L b.val) h.nn h.out
      rw [shortCell,countsLoad] at e
      exact e
    exact (final_growth hu b hc hi t i V (L b.val) (h.pos _) h.nn h.out).trans payment
  intro a ha i j g w t
  have nn := fun i j w => (h.cap a ha i j w).1
  have le := fun i j w => (h.cap a ha i j w).2
  obtain ⟨cut,payment|payment⟩ := h.next a ha i j w _ (FitsSummary.ofDesc t)
  · refine cover_local hu (ha.trans b.isLt) t _ ?_ (L a) (h.pos _) ?_ payment
    · intro p; rw [countsLoad]
    exact fun _ m => step_charge hi m t i j _ _ (h.mono a) (h.pos _) nn le
  exact (step_growth hu (ha.trans b.isLt) hi t i j _ _ (h.mono a) (h.pos _) nn le).trans payment

#print axioms RecentEstimate.toWord
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
