import Uniform2754LateProductStep

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed
open Paired.Forest.Single.Prefix.Mixed.Packed
open _root_.Alias29.Radix

open Finset

theorem initial_grid (n u k : ℕ) (f : Table) :
    schedule (Fine.grid n u 0 (origin k)) f = f := by
  have eq : (startRate u 0,startRate u 0) = (0 : Half) := by
    simp [startRate,num]
  change schedule (List.replicate (n-k) (startRate u 0,startRate u 0)) f = f
  rw [eq]
  have h := noneLeft (n-k) [] f
  rw [List.append_nil] at h
  exact h

def average (n u : ℕ) (c : ℕ → ℚ) :=
  (∑ k ∈ range (n+1), (n.choose k:ℚ) * (((u-1:ℕ):ℚ)^(n-k) * c k)) / (u:ℚ)^n

/-- The layers numbered one to seven use the same slot certificate.
Layer zero needs only the centered coefficient. -/
structure Series (K : KernelRate) (n u S : ℕ) (B : ℕ → Bank) (C : ℕ → Cost) : Prop where
  large : ∀ b, 1 ≤ b → b ≤ 8 → (B b).large
  link : ∀ b, 1 ≤ b → b < 8 → (B b).P = (B (b+1)).Q
  pos : ∀ b i k, 0 ≤ C b i k
  rows : ∀ b, 1 ≤ b → b < 8 → ∀ i k, k ≤ n →
    ∃ cap : ℚ, Certified (n-k) u b (ratio (B b) (B (b+1)))
      (contraction K u b k i (B (b+1)) (C (b+1))) cap ∧ cap + 1/S ≤ C b i k
  initial : ∀ k ≤ n, contraction K u 0 k false (B 1) (C 1) 0 0 + 1/S ≤ C 0 false k

theorem root_le {n u S : ℕ} {K : KernelRate} {B : ℕ → Bank} {C : ℕ → Cost} {T : Page}
    (spec : KernelSpec K) (hu : Width u) (hn : n ≤ 28) (hs : 0 < S)
    (cs : Series K n u S B C)
    (last : Dominated n S (B 8) (C 8) T.detailed) :
    starting u n false (decode S (atBlock u n 8 (allFine n) T 0).detailed) ≤ average n u (C 0 false) := by
  let Q := atBlock u n 8 (allFine n) T
  have before' (b : ℕ) (hb : b < 8) :
      Q b = Packed.step u n (allFine n) b (Q (b+1)) :=
    before u n 8 (allFine n) T b hb
  have dom (t b : ℕ) (ht : t+b = 8) (hb : 1 ≤ b) :
      Dominated n S (B b) (C b) (Q b).detailed := by
    induction t generalizing b with
    | zero =>
      have eq : Q 8 = T := lastBlock u n 8 (allFine n) T
      rw [show b=8 by omega,eq]
      exact last
    | succ t ih =>
      have hi : b < 8 := by omega
      have ha := cs.large b hb (by omega)
      rw [before' b hi]
      intro i j w hw
      obtain ⟨cap,cert,hcap⟩ := cs.rows b hb hi i w.k
        (by have := hw.1; omega)
      exact (ordinary_bound spec hu hn hs ha (cs.large (b+1) (by omega) hi).valid
        (cs.link b hb hi) (cs.pos _) (ih (b+1) (by omega) (by omega)) hw cert).trans
          (mul_le_mul_of_nonneg_right hcap (weight_pos ha.valid w).le)
  rw [starting,average]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hw : Valid n (origin k) := by simp [Valid,Legal,origin,h]
  change decode S (Q 0).detailed false false (origin k) ≤ _
  rw [before' 0 (by decide)]
  refine (step_le hu hs hw.1 false false (Q 1)).trans ?_
  rw [initial_grid]
  have p := contraction_le (u:=u) (b:=0) spec false false (cs.large 1 le_rfl (by decide)).valid
    (cs.pos _) (dom 7 1 rfl le_rfl) hw hn 0 0 (by simpa [origin] using h)
  simp [carry,origin,premium] at p
  exact (add_le_add p le_rfl).trans (cs.initial k h)

#print axioms root_le
end Uniform2754.LateProduct
