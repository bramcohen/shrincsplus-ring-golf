import Uniform2754HighSourceOrderedEventOrdPairPot
import Uniform2754HighSourceOrderedEventOrdListPotSub
/-!
Run-merging identities and closed-form bounds for `listPot`.  No `sorry`.  Additive, new names; independent of the Site chain.

`listPot_eq_pow`        : `listPot Lam kap l = Lam ^ l.length * kap ^ l.sum`.
`listPot_perm`          : `listPot` is invariant under permutations of the run list.
`listPot_mono_Lam`      : `listPot` is monotone in `Lam ≥ 0` (for `0 ≤ kap`).
`listPot_merge_cons`    : `listPot Lam kap ((a + b) :: l) * Lam = listPot Lam kap (a :: b :: l)`.
`listPot_merge_cons_le` : merging the first two runs lowers `listPot` when `1 ≤ Lam`, `0 ≤ kap`.
`listPot_merge_mid`     : merging any two adjacent runs saves one factor `Lam`.
`listPot_merge_mid_le`  : merging any two adjacent runs lowers `listPot` when `1 ≤ Lam`, `0 ≤ kap`.
`listPot_collapse_eq`   : for `l ≠ []`, `runPot Lam kap l.sum * Lam ^ (l.length - 1) = listPot Lam kap l`.
`runPot_sum_le_listPot` : for `l ≠ []`, `1 ≤ Lam`, `0 ≤ kap`, `runPot Lam kap l.sum ≤ listPot Lam kap l`.
`listPot_le_of_sum_le`  : `l1.length ≤ l2.length` and `l1.sum ≤ l2.sum` imply `listPot l1 ≤ listPot l2` (`1 ≤ Lam`, `1 ≤ kap`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
noncomputable section

theorem listPot_eq_pow (Lam kap : ℝ) : ∀ l : List ℕ, listPot Lam kap l = Lam ^ l.length * kap ^ l.sum := by
  intro l
  induction l with
  | nil => simp [listPot]
  | cons n l ih =>
    simp only [listPot, runPot, List.length_cons, List.sum_cons, ih, pow_succ, pow_add]
    ring

theorem listPot_perm (Lam kap : ℝ) {l1 l2 : List ℕ} (h : l1.Perm l2) :
    listPot Lam kap l1 = listPot Lam kap l2 := by
  rw [listPot_eq_pow, listPot_eq_pow, h.length_eq, h.sum_eq]

theorem listPot_mono_Lam {L1 L2 kap : ℝ} (hL1 : 0 ≤ L1) (h : L1 ≤ L2) (hk : 0 ≤ kap) (l : List ℕ) :
    listPot L1 kap l ≤ listPot L2 kap l := by
  rw [listPot_eq_pow, listPot_eq_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL1 h l.length) (pow_nonneg hk l.sum)

theorem listPot_merge_cons (Lam kap : ℝ) (a b : ℕ) (l : List ℕ) :
    listPot Lam kap ((a + b) :: l) * Lam = listPot Lam kap (a :: b :: l) := by
  simp only [listPot]
  calc
    runPot Lam kap (a + b) * listPot Lam kap l * Lam
      = (runPot Lam kap (a + b) * Lam) * listPot Lam kap l := by ring
    _ = (runPot Lam kap a * runPot Lam kap b) * listPot Lam kap l := by rw [runPot_add]
    _ = runPot Lam kap a * (runPot Lam kap b * listPot Lam kap l) := by ring

theorem listPot_merge_cons_le {Lam kap : ℝ} (hL : 1 ≤ Lam) (hk : 0 ≤ kap) (a b : ℕ) (l : List ℕ) :
    listPot Lam kap ((a + b) :: l) ≤ listPot Lam kap (a :: b :: l) := by
  rw [← listPot_merge_cons]
  have h0 : 0 ≤ listPot Lam kap ((a + b) :: l) := listPot_nonneg (zero_le_one.trans hL) hk _
  nlinarith

theorem listPot_merge_mid (Lam kap : ℝ) (l1 l2 : List ℕ) (a b : ℕ) :
    listPot Lam kap (l1 ++ (a + b) :: l2) * Lam = listPot Lam kap (l1 ++ a :: b :: l2) := by
  rw [listPot_append, listPot_append, mul_assoc, listPot_merge_cons]

theorem listPot_merge_mid_le {Lam kap : ℝ} (hL : 1 ≤ Lam) (hk : 0 ≤ kap) (l1 l2 : List ℕ) (a b : ℕ) :
    listPot Lam kap (l1 ++ (a + b) :: l2) ≤ listPot Lam kap (l1 ++ a :: b :: l2) := by
  rw [← listPot_merge_mid]
  have h0 : 0 ≤ listPot Lam kap (l1 ++ (a + b) :: l2) := listPot_nonneg (zero_le_one.trans hL) hk _
  nlinarith

theorem listPot_collapse_eq (Lam kap : ℝ) {l : List ℕ} (hl : l ≠ []) :
    runPot Lam kap l.sum * Lam ^ (l.length - 1) = listPot Lam kap l := by
  rw [listPot_eq_pow]
  unfold runPot
  have hlen : 1 ≤ l.length := List.length_pos_of_ne_nil hl
  have hpow : Lam * Lam ^ (l.length - 1) = Lam ^ l.length := by
    rw [← pow_succ', Nat.sub_add_cancel hlen]
  calc
    Lam * kap ^ l.sum * Lam ^ (l.length - 1)
      = (Lam * Lam ^ (l.length - 1)) * kap ^ l.sum := by ring
    _ = Lam ^ l.length * kap ^ l.sum := by rw [hpow]

theorem runPot_sum_le_listPot {Lam kap : ℝ} (hL : 1 ≤ Lam) (hk : 0 ≤ kap) {l : List ℕ} (hl : l ≠ []) :
    runPot Lam kap l.sum ≤ listPot Lam kap l := by
  rw [← listPot_collapse_eq Lam kap hl]
  have h0 : 0 ≤ runPot Lam kap l.sum := runPot_nonneg (zero_le_one.trans hL) hk l.sum
  have h1 : 1 ≤ Lam ^ (l.length - 1) := one_le_pow₀ hL
  nlinarith

theorem listPot_le_of_sum_le {Lam kap : ℝ} (hL : 1 ≤ Lam) (hk : 1 ≤ kap) {l1 l2 : List ℕ}
    (hlen : l1.length ≤ l2.length) (hsum : l1.sum ≤ l2.sum) :
    listPot Lam kap l1 ≤ listPot Lam kap l2 := by
  rw [listPot_eq_pow, listPot_eq_pow]
  exact mul_le_mul (pow_le_pow_right₀ hL hlen) (pow_le_pow_right₀ hk hsum)
    (pow_nonneg (zero_le_one.trans hk) l1.sum) (pow_nonneg (zero_le_one.trans hL) l2.length)

#print axioms listPot_eq_pow
#print axioms listPot_perm
#print axioms listPot_mono_Lam
#print axioms listPot_merge_cons
#print axioms listPot_merge_cons_le
#print axioms listPot_merge_mid
#print axioms listPot_merge_mid_le
#print axioms listPot_collapse_eq
#print axioms runPot_sum_le_listPot
#print axioms listPot_le_of_sum_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
