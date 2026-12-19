import Uniform2754HighSourceOrderedEventOrdRec
import Uniform2754HighSourceOrderedEventSpecialTab
/-!
No ordinary pins before date 10 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`Near path t T` : every node of `T` is within `2^t - 1` of `path t` (offset `dl path t x` below `2^t`, or above `2050 - 2^t`).
The nodes of the core at date `t` are descendants of roots (roots sit at offset `+-1`), each step of the kid map at most doubles the offset plus one,
so they are `Near` (the exact maximum reach at date `t` is `2^t - 1`, checked over all bit sequences up to date 10; `3 * 2^(t-2)` is too small from date 3).
* `ordNodes_empty_of_near` : for `t <= 9` two nodes `x`, `sh x` (offset 1024 apart) cannot both be `Near`, so `ordNodes R T = empty`.
* `GCp_zero_early` : for dates `t + i <= 9`, `GCp n t T Q = 0` unless `Q i = empty`.
* `GCp_zero_of_pin_early` : `GCp n 0 empty Q = 0` as soon as some `Q i` with `i <= 9` is nonempty; so `wo` only sums pin families supported on dates `>= 10`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def Near (path : ℕ → Site) (t : ℕ) (T : Finset Site) : Prop :=
  ∀ x ∈ T, dl path t x < 2 ^ t ∨ 2050 - 2 ^ t ≤ dl path t x

theorem pow_le_512 {t : ℕ} (ht : t ≤ 9) : 2 ^ t ≤ 512 := by
  calc 2 ^ t ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) ht
    _ = 512 := by norm_num

section N
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
include hp

theorem near_kid {t : ℕ} (ht : t ≤ 9) {Y : Finset Site} (hY : Near path t Y) :
    Near path (t + 1) (kids Y) := by
  intro c hc
  rw [mem_kids] at hc
  obtain ⟨x, hx, b, rfl⟩ := hc
  have h1 := dl_kid path bit hp t x b
  have h2 := hY x hx
  have h3 := dl_lt path t x
  have h4 := pow_le_512 ht
  have h5 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  have h6 : (bit t).toNat ≤ 1 := Bool.toNat_le _
  have h7 : b.toNat ≤ 1 := Bool.toNat_le _
  rw [h1, h5]
  omega

theorem near_roots (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrs : ∀ a, roots (a + 1) ⊆ {rt path bit a}) (t : ℕ) : Near path t (roots t) := by
  intro x hx
  cases t with
  | zero => rw [hr0] at hx; exact absurd hx (Finset.notMem_empty x)
  | succ a =>
    have hxr := Finset.mem_singleton.mp (hrs a hx)
    subst hxr
    rw [dl_rt path bit hp a]
    have h2 : 2 ≤ 2 ^ (a + 1) := by
      have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have h5 : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      omega
    cases bit a <;> simp only [epsv, if_true, if_false, Bool.false_eq_true, ite_true, ite_false] <;> omega

end N

theorem ordNodes_empty_of_near (path : ℕ → Site) {t : ℕ} (ht : t ≤ 9) {R T : Finset Site}
    (hT : Near path t T) : ordNodes R T = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxT, _, hc⟩ := mem_ordNodes.1 hx
  have h4 := pow_le_512 ht
  rcases hc with ⟨hsT, _⟩ | ⟨y, hyT, _, hyx⟩
  · have h1 := hT x hxT
    have h2 := hT (sh x) hsT
    have h3 := dl_sh path t x
    have h5 := dl_lt path t x
    rw [h3] at h2
    omega
  · have h1 := hT y hyT
    have h2 := hT x hxT
    have h3 := dl_sh path t y
    have h5 := dl_lt path t y
    rw [hyx] at h3
    rw [h3] at h2
    omega

section G
variable {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) {a b : ℕ → ℚ}
  (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
  (hr0 : roots 0 = ∅) (hrs : ∀ a, roots (a + 1) ⊆ {rt path bit a})
include hp hr0 hrs

theorem GCp_zero_early : ∀ (n t : ℕ) (T : Finset Site), Near path t T →
    ∀ (Q : Fin (n + 1) → Finset Site) (i : Fin (n + 1)), t + i.val ≤ 9 → Q i ≠ ∅ →
      GCp q r F roots a b n t T Q = 0 := by
  intro n
  induction n with
  | zero =>
    intro t T hT Q i hi hne
    have hi0 : i = 0 := Fin.fin_one_eq_zero i
    subst hi0
    have hon : ordNodes (roots t) T = ∅ :=
      ordNodes_empty_of_near path (by simpa using hi) hT
    simp only [GCp]
    rw [if_neg]
    intro h
    exact hne (h.symm.trans hon)
  | succ n ih =>
    intro t T hT Q i hi hne
    simp only [GCp]
    by_cases h0 : ordNodes (roots t) T = Q 0
    · rw [if_pos h0]
      have hi0 : i ≠ 0 := by
        intro e
        subst e
        have hon : ordNodes (roots t) T = ∅ :=
          ordNodes_empty_of_near path (by simpa using hi) hT
        exact hne (h0.symm.trans hon)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
      have hsum : ∑ T' ∈ (kids (T ∪ roots t)).powerset,
          (if coreOK (roots t) T T' then
            (F (t + 1) / (q * r t + F (t + 1))) ^ T'.card *
              GCp q r F roots a b n (t + 1) T' (Fin.tail Q)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun T' hT' => ?_
        have hsub : T' ⊆ kids (T ∪ roots t) := Finset.mem_powerset.mp hT'
        have hnear : Near path (t + 1) T' := by
          intro x hx
          have hU : Near path t (T ∪ roots t) := by
            intro y hy
            rcases Finset.mem_union.mp hy with h | h
            · exact hT y h
            · exact near_roots path bit hp roots hr0 hrs t y h
          exact near_kid path bit hp (by simp at hi; omega) hU x (hsub hx)
        have hj : (t + 1) + j.val ≤ 9 := by simp at hi; omega
        have hz := ih (t + 1) T' hnear (Fin.tail Q) j hj hne
        split_ifs
        · rw [hz, mul_zero]
        · rfl
      rw [hsum]
      simp
    · rw [if_neg h0]

theorem GCp_zero_of_pin_early (n : ℕ) (Q : Fin (n + 1) → Finset Site) (i : Fin (n + 1))
    (hi : i.val ≤ 9) (hne : Q i ≠ ∅) : GCp q r F roots a b n 0 ∅ Q = 0 :=
  GCp_zero_early roots path bit hp hr0 hrs n 0 ∅ (fun x hx => absurd hx (Finset.notMem_empty x))
    Q i (by omega) hne

end G

#print axioms GCp_zero_early
#print axioms GCp_zero_of_pin_early
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
