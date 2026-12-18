import Uniform2754WorkerCoverPackDigits
namespace Uniform2754.EndCoverDP.Pack

private theorem fold_rep (k w : ℕ) (f g : Arc → ℕ) (l : List Arc)
    (h : ∀ A ∈ l, Rep k (f A) (g A) w) (x y v : ℕ) (hx : Rep k x y v) :
    Rep k (l.foldl (fun a A => a + f A) x) (l.foldl (fun a A => a + g A) y)
      (v + l.length*w) := by
  induction l generalizing x y v with
  | nil => simpa using hx
  | cons A t ih =>
    rw [List.foldl_cons, List.foldl_cons, List.length_cons, add_mul, one_mul]
    rw [show v + (t.length*w+w) = v+w+t.length*w by omega]
    exact ih (fun a ha => h a (by simp [ha])) _ _ _ (hx.add (h A (by simp)))

private theorem arcs_rep (i k w : ℕ) (hi : i < 2048) (f g : Arc → ℕ)
    (h : ∀ A ∈ arcsAt i, Rep k (f A) (g A) (w/16 + w/64)) :
    Rep k ((arcsAt i).foldl (fun a A => a + f A) 0)
      ((arcsAt i).foldl (fun a A => a + g A) 0) w := by
  apply (fold_rep k _ f g _ h 0 0 0 (Rep.zero _ _)).weaken
  rw [arcsAt_fast hi, List.length_map, List.length_range]
  omega

private theorem weight_le {A : Arc} {i : ℕ} (h : A ∈ arcsAt i) : A.v ≤ 1024 := by
  rw [arcsAt, List.mem_filter, allArcs, List.mem_flatMap] at h
  obtain ⟨⟨j,_,hj⟩,_⟩ := h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
  change EndCovers.arcWeight j x ≤ 1024
  unfold EndCovers.arcWeight
  simp only [Nat.shiftRight_eq_div_pow]
  split_ifs <;> first | exact Nat.div_le_self _ _ | omega

def Valid (lo : ℕ) (row : Row) : Prop :=
  ∀ (prev : Option ℕ) (i c k fuel : ℕ), lo ≤ i → c + k < fuel → k < 78 →
    Rep k (row prev i c) (countFrom fuel prev i c k) (budget c k)

private theorem step_valid {row : Row} {i : ℕ} (hi : i < 2048)
    (h : Valid (i+1) row) (prev : Option ℕ) (c k fuel : ℕ)
    (hf : c+k < fuel) (hk : k < 78) :
    Rep k (step row prev i c) (countFrom fuel prev i c k) (budget c k) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    rw [countFrom, if_neg (by omega : ¬2048 ≤ i), step, sumLevels_eq, ← arcsAt_fast hi]
    · apply Rep.reduce _ hk
      apply arcs_rep i k _ hi
      intro A ha
      have hb := arcsAt_mem_lt ha
      simp only [lookupKey_eq]
      split
      · apply Rep.add
        · cases k with
          | zero => exact Rep.shift_zero _ _
          | succ k =>
            apply (h (some i) A.b c k fuel hb (by omega) (by omega)).shift.weaken
            simp [budget, pow_succ, ← mul_assoc]
        · cases c with
          | zero => exact Rep.zero _ _
          | succ c =>
            simp only
            split
            · exact Rep.zero _ _
            · apply ((h (some i) A.b c k fuel hb (by omega) hk).scale A.v).weaken
              have hv := weight_le ha
              apply (Nat.mul_le_mul_right (budget c k) hv).trans
              rw [show budget (c+1) k = 65536 * budget c k by unfold budget; rw [pow_succ']; ring]
              omega
      · exact Rep.zero _ _
    · omega

theorem block_valid (n lo : ℕ) (next : Row) (hs : lo + 2^n ≤ 2048)
    (h : Valid (lo + 2^n) next) : Valid lo (block n lo next) := by
  induction n generalizing lo next with
  | zero =>
    simp only [pow_zero] at h hs
    intro prev i c k fuel hi hf hk
    rw [block]
    dsimp only
    split
    · exact h prev i c k fuel (by omega) hf hk
    · have he : i = lo := by omega
      subst i
      exact step_valid (by omega) h prev c k fuel hf hk
  | succ n ih =>
    rw [pow_succ] at hs h
    have hr : Valid (lo + 2^n) (block n (lo + 2^n) next) := by
      apply ih _ _ (by omega)
      rwa [show lo + 2^n + 2^n = lo + 2^n * 2 by omega]
    intro prev i c k fuel hi hf hk
    rw [block]
    dsimp only
    split
    · exact hr prev i c k fuel (by omega) hf hk
    · exact ih lo _ (by omega) hr prev i c k fuel hi hf hk

theorem terminal_valid : Valid 2048 terminal := by
  intro prev i c k fuel hi hf hk
  cases fuel with
  | zero => omega
  | succ fuel =>
    have he : countFrom (fuel+1) prev i c k = if c = 0 ∧ k = 0 then 1 else 0 := by
      by_cases h : i = 2048
      · subst i
        rw [countFrom]
      rw [countFrom, if_pos hi]
      exact h
    rw [he, terminal]
    by_cases hc : c = 0
    · subst c
      cases k with
      | zero =>
        simp [Rep, budget, Nat.ModEq]
        exact ⟨0, by simp⟩
      | succ k =>
        simp only [if_pos, Nat.succ_ne_zero, and_false, if_false]
        refine ⟨by omega,1,?_,by simp [Nat.ModEq]⟩
        rw [one_mul, pow_succ, ← mul_assoc]
        apply Nat.le_mul_of_pos_left
        unfold budget B
        positivity
    · simp only [hc, false_and, if_false]
      exact Rep.zero _ _

theorem digit_packed {c k : ℕ} (hc : c ≤ 2) (hk : k < 78) :
    digit k (packed c) = coverCount c k := by
  have h := block_valid 11 0 terminal (by decide) terminal_valid
  exact (h none 0 c k 2048 le_rfl (by omega) hk).digit_eq (budget_lt hc hk)

#print axioms digit_packed
end Uniform2754.EndCoverDP.Pack
