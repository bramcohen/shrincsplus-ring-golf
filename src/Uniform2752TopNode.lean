import Uniform2752TopCaps

/-! Availability of one HT3 join, including reduction modulo 56.
Embed each fresh draw into a complete rectangle of quotient/residue pairs.
This preserves equality of the full draws, so the twin filter is unchanged.
The comparison costs a multiplicative factor on the rare event. -/

namespace Uniform2752.Top
open Finset ShrincsGolfCandidate.Match
set_option autoImplicit false

variable {N b k n t : ℕ}

def residue (hb : 0 < b) (x : Fin N) : Fin b := ⟨x.val % b, Nat.mod_lt _ hb⟩

def pad (N : ℕ) (hb : 0 < b) : Fin N ↪ Fin (N / b + 1) × Fin b where
  toFun x := (⟨x.val / b, Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le)⟩, residue hb x)
  inj' := by
    intro x y e
    have h1 : x.val / b = y.val / b := congrArg (fun v => v.1.val) e
    have h2 : x.val % b = y.val % b := congrArg (fun v => v.2.val) e
    apply Fin.ext
    calc
      x.val = x.val % b + b * (x.val / b) := (Nat.mod_add_div x.val b).symm
      _ = y.val := by rw [h1, h2, Nat.mod_add_div]

theorem balanced (q b : ℕ) : Bal (Prod.snd : Fin q × Fin b → Fin b) := by
  intro r
  have eq : (univ.filter fun v : Fin q × Fin b => v.2 = r) = univ ×ˢ {r} := by
    ext ⟨i, j⟩
    simp [eq_comm]
  simp [eq]

theorem pad_size (hn : 2^119 ≤ N) (hb : 0 < b) (hm : b ≤ 2^19) (hk : k ≤ 2^15) :
    65535 / 65536 * ((↑((N / b + 1) * b) : ℝ) ^ k) ≤ (N : ℝ)^k := by
  have base : (1 + -(1 / 2^32 : ℝ)) * ((↑((N / b + 1) * b) : ℝ)) ≤ N := by
    have top : (N / b + 1) * b ≤ N + b := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self N b) _
    have small : 4294967295 * ((N / b + 1) * b) ≤ 4294967296 * N := by omega
    have hs : (4294967295 : ℝ) * (↑((N / b + 1) * b) : ℝ) ≤ 4294967296 * N := by
      exact_mod_cast small
    linarith
  have hkr : (k : ℝ) ≤ 2^15 := by exact_mod_cast hk
  have ratio : (65535 / 65536 : ℝ) ≤ (1 + -(1 / 2^32 : ℝ)) ^ k :=
    le_trans (by linarith) (one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 2^32) by norm_num) k)
  calc
    _ ≤ (1 + -(1 / 2^32 : ℝ)) ^ k * (↑((N / b + 1) * b) : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right ratio (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (by positivity)) base _

/-- Uniform comparison on the examined coordinates only. -/
theorem pad_event (hn : 2^119 ≤ N) (hb : 0 < b) (hm : b ≤ 2^19) (hk : k ≤ 2^15)
    (P : (Fin k → Fin N) → Prop) (Q : (Fin k → Fin (N / b + 1) × Fin b) → Prop)
    (imp : ∀ f, P f → Q (fun i => pad N hb (f i))) :
    65535 / 65536 * pr P ≤ pr Q := by
  classical
  have hc : #{f | P f} ≤ #{g | Q g} := by
    refine card_le_card_of_injOn (fun f i => pad N hb (f i)) ?_ ?_
    · intro f hf
      exact mem_filter.mpr ⟨mem_univ _, imp f (mem_filter.mp hf).2⟩
    · intro f _ g _ e
      exact funext fun i => (pad N hb).injective (congrFun e i)
  have pos : 0 < N := by omega
  rw [pr_card, pr_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod]
  simp only [Fintype.card_fin, Nat.cast_pow]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (65535 / 65536 : ℝ),
    mul_assoc]
  exact mul_le_mul (Nat.cast_le.mpr hc) (pad_size hn hb hm hk) (by positivity) (by positivity)

theorem pad_count (hb : 0 < b) (U I J : Finset (Fin k)) (f : Fin k → Fin N) :
    cntU Prod.snd U I J (fun i => pad N hb (f i)) = cntU (residue hb) U I J f := by
  have unique (i : Fin k) : Uniq U (fun j => pad N hb (f j)) i ↔ Uniq U f i := by
    simp only [Uniq, ne_eq, (pad N hb).injective.eq_iff]
  simp only [cntU, unique]
  rfl

/-- Use the three separate one-repeat cases. Replacing them all with
`(n-2, n-2)` would lose too many entries at the modulus-one joins. -/
structure Tested (b n t u : ℕ) : Prop where
  positive : 0 < u
  full : pT (Fin b) n n t ≤ u * (1023 : ℝ) / 2^152
  left : pT (Fin b) (n-2) n t ≤ 1 / 2^100
  both : pT (Fin b) (n-1) (n-1) t ≤ 1 / 2^100
  right : pT (Fin b) n (n-2) t ≤ 1 / 2^100

theorem tested_four (hb : 0 < b) (h : PairBounds b n t) : Tested b n t 4 := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have reduced : pT (Fin b) (n-2) (n-2) t ≤ 1 / 2^100 := h.2.trans (by norm_num)
  exact ⟨by decide, h.1.trans (by norm_num),
    (pT_anti le_rfl (by omega) t).trans reduced,
    (pT_anti (by omega) (by omega) t).trans reduced,
    (pT_anti (by omega) le_rfl t).trans reduced⟩

theorem one_full {m : ℕ} (fits : t ≤ n * m) : pT (Fin 1) n m t = 0 := by
  have eq (f : Fin n → Fin 1) (g : Fin m → Fin 1) : cnt f g = n * m := by
    have h : ∀ p : Fin n × Fin m, f p.1 = g p.2 := fun _ => Subsingleton.elim _ _
    simp [cnt, h]
  rw [pT, pr_congr (Q := fun _ => False) fun p => by rw [eq]; simpa using fits]
  simp [pr]

theorem tested_one (fits : t ≤ (n-2) * n) : Tested 1 n t 1 := by
  have full : t ≤ n * n := fits.trans (Nat.mul_le_mul_right n (by omega))
  have both : t ≤ (n-1) * (n-1) := by
    by_cases h : n < 2
    · simp [Nat.sub_eq_zero_of_le h.le] at fits; omega
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      rw [show 2+a-2 = a by omega, show 2+a-1 = 1+a by omega] at *
      nlinarith
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rw [one_full full]; positivity
  · rw [one_full fits]; positivity
  · rw [one_full both]; positivity
  · rw [one_full (by rwa [Nat.mul_comm] : t ≤ n * (n-2))]; positivity

/-- Two disjoint lists selected among k examined inputs. A match counts
only if both full words appear exactly once in the examined set. -/
theorem Tested.local_bound {u : ℕ} (test : Tested b n t u)
    (hn : 2^119 ≤ N) (hb : 0 < b) (hm : b ≤ 2^19) (hk : k ≤ 2^15)
    (I J : Finset (Fin k)) (hd : Disjoint I J) (hi : n ≤ #I) (hj : n ≤ #J) :
    pr (fun f : Fin k → Fin N => cntU (residue hb) univ I J f < t) ≤ (u : ℝ) / 2^142 := by
  let W := Fin (N / b + 1) × Fin b
  have size : (2:ℝ)^119 ≤ Fintype.card W := by
    have lt : N < (N / b + 1) * b := (Nat.div_lt_iff_lt_mul hb).mp (by omega)
    simp only [W, Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast hn.trans lt.le
  have hu : (1 : ℝ) ≤ u := by exact_mod_cast test.positive
  have avail : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have upper := node_le' (Prod.snd : W → Fin b) (balanced _ _) univ I J hd
    (subset_univ _) (subset_univ _) hi hj
    (show #(univ : Finset (Fin k)) ≤ 2^15 by simpa) _ test.left test.both test.right
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 65535 / 65536 by norm_num)).mp
  refine (pad_event hn hb hm hk _ (fun f => cntU Prod.snd univ I J f < t)
    (fun f hf => by rwa [pad_count])).trans (upper.trans ?_)
  calc
    _ ≤ u * (1023:ℝ) / 2^152 + (2^15)^2 * (1 / 2^100 / 2^119) +
        (2^15)^4 * (1 / (2^119)^2) := by
      push_cast
      gcongr
      exact test.full
      all_goals norm_num
    _ ≤ _ := by linarith only [hu]

#print axioms balanced
#print axioms pad_size
#print axioms pad_event
#print axioms pad_count
#print axioms tested_four
#print axioms one_full
#print axioms tested_one
#print axioms Tested.local_bound
end Uniform2752.Top
