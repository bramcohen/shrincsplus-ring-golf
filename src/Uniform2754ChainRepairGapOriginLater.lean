import Uniform2754ChainRepairGapOriginEstimate

/-! For dates in later blocks, separate the first transition from the
remaining window checks. Above the cutoff the first transition costs
at most the cap for block one, since the origin has no side loads. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def startStep (u n k : ℕ) (F : Scalar) :=
  avg fun r => wholeRow u 0 n (origin k) false false F r (counts 0 0)

def startQuote (u n cut : ℕ) (D : ℚ) (F : Scalar) (k : ℕ) :=
  if k ≤ cut then max 0 (startStep u n k F) else D

structure Later (n u cut : ℕ) (b : Fin 11) (c : ℕ) (V : Summary → ℕ → ℚ)
    (Q : ℕ → Scalar) (D : ℕ → ℚ) : Prop where
  pos : ∀ a, 0 ≤ D a
  out : ∀ s r, 0 ≤ V s r ∧ V s r ≤ D b.val
  cap : ∀ a, a < b.val → ∀ i j w, 0 ≤ Q (a+1) i j w ∧ Q (a+1) i j w ≤ D a
  last : ∀ i j w s, FitsSummary n w s →
    packed u b.val n s (clipped n (w.k+w.x) cut
      (shortCell u n b c (s.pop 0) i (V s)) (D b.val)) ≤ Q b.val i j w ∨
      swell n * D b.val ≤ Q b.val i j w
  next : ∀ a, 0 < a → a < b.val → ∀ i j w s, FitsSummary n w s →
    packed u a n s (clipped n (w.k+w.x) cut
      (fun x y => avg (fun r => wholeRow u a n w i j (Q (a+1)) r (counts x y))) (D a)) ≤
        Q a i j w ∨ swell n * D a ≤ Q a i j w

def attach (n : ℕ) (D : ℕ → ℚ) (Q : ℕ → Scalar) (q : ℕ → ℚ) (a : ℕ) :=
  if a = 0 then originQ n (D 0) q else Q a

variable {n u cut c : ℕ} {b : Fin 11} {V : Summary → ℕ → ℚ}
  {Q : ℕ → Scalar} {D : ℕ → ℚ}

theorem Later.estimate (later : Later n u cut b c V Q D) (hb : 0 < b.val)
    (q : ℕ → ℚ) (bill : ∀ k ≤ n, startQuote u n cut (D 0) (Q 1) k ≤ q k) :
    Estimate n u cut b c V (attach n D Q q) D := by
  refine ⟨later.pos,later.out,?_,?_,?_⟩
  · simpa only [attach,Nat.succ_ne_zero,if_false] using later.cap
  · simpa only [attach,if_neg hb.ne'] using later.last
  intro a ha i j w s fit
  by_cases z : a = 0
  · subst a
    simp only [attach,if_true,Nat.succ_ne_zero,if_false]
    by_cases h : i = false ∧ j = false ∧ w = origin w.k
    · left
      rw [originQ,if_pos h]
      obtain ⟨rfl,rfl,hw⟩ := h
      have hfit : FitsSummary n (origin w.k) s := by rw [← hw]; exact fit
      have hk : w.k ≤ n := by simpa [origin] using hfit.size
      rw [origin_packed hfit]
      have hx : w.x = 0 := congrArg Window.x hw
      simp only [clipped,hx,add_zero,gt_iff_lt,Nat.not_lt.mpr hk,if_false,pow_zero,one_mul]
      exact le_trans (by rw [startQuote,startStep,← hw]) (bill w.k hk)
    · right
      rw [originQ,if_neg h]
  simpa only [attach,if_neg z,Nat.succ_ne_zero,if_false] using
    later.next a (Nat.pos_of_ne_zero z) ha i j w s fit

theorem attach_starting (u n : ℕ) (D : ℕ → ℚ) (Q : ℕ → Scalar) (q : ℕ → ℚ) :
    starting u n false (attach n D Q q 0) =
      (∑ k ∈ range (n+1), (n.choose k : ℚ) * (((u-1:ℕ):ℚ)^(n-k) * q k)) / (u:ℚ)^n := by
  rw [attach,if_pos rfl,origin_starting]

#print axioms Later.estimate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
