import Uniform2754HighSourceOrderedEventOrdFreePairs
/-!
The free tree: a free antipodal pair of depth `D` has `2^D` disjoint leaves (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`FTree Q t D y` : the antipodal pair `{y, sh y}` at date `t + D` is pinned (`y, sh y ∈ Q (t + D)`) and, for `D >= 1`, both its sites are kids of pinned parents `p, p'`
(`step p b = y`, `step p' b' = sh y`) of date `t + D - 1` that are the roots of free trees of depth `D - 1`; at `D = 0` the pair is a leaf (a born pair, or where the tree is cut).
`ftree_truncate` : a tree of depth `D + k` contains one of depth `D` at the dates `t + k`.
`ftree_leaves` : for `D <= 8`, a tree of depth `D` has a set `L ⊆ Q t` of at least `2^D` leaves; every leaf `z` reaches `y` or `sh y` in a block of size `cblk D = 2^(D+1) - 2`
(`zc y = 2^D zc z + j` or `zc (sh y) = 2^D zc z + j`, `j <= cblk D`); the two subtrees' leaves are disjoint because `p, p'` are at offset 512 / 1536 / 1537 (the four cases
`p, sh p` against `p', sh p'` give offsets in `{512, 1537, 1536, 2561, 2560, -512, 513}`, none of which fits in a block of at most 511 sites).
`ftree_truncated_count` : a tree of ANY depth `D` has at least `2^(min D 8)` leaves at date `t + (D - min D 8)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def FTree (Q : ℕ → Finset Site) (t : ℕ) : ℕ → Site → Prop
  | 0, y => y ∈ Q t ∧ sh y ∈ Q t
  | D + 1, y => y ∈ Q (t + D + 1) ∧ sh y ∈ Q (t + D + 1) ∧
      ∃ p p' : Site, ∃ b b' : Bool, step p b = y ∧ step p' b' = sh y ∧ FTree Q t D p ∧ FTree Q t D p'

def cblk (D : ℕ) : ℕ := 2 ^ (D + 1) - 2

theorem cblk_succ (D : ℕ) : cblk (D + 1) = 2 * cblk D + 2 := by
  unfold cblk
  have h1 : 2 ≤ 2 ^ (D + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (D + 1 + 1) = 2 * 2 ^ (D + 1) := by ring
  omega

theorem ftree_mem {Q : ℕ → Finset Site} {t D : ℕ} {y : Site} (h : FTree Q t D y) :
    y ∈ Q (t + D) ∧ sh y ∈ Q (t + D) := by
  cases D with
  | zero =>
    simp only [FTree] at h
    exact h
  | succ D =>
    simp only [FTree] at h
    exact ⟨h.1, h.2.1⟩

theorem ftree_truncate {Q : ℕ → Finset Site} :
    ∀ (D k t : ℕ) (y : Site), FTree Q t (D + k) y → FTree Q (t + k) D y := by
  intro D
  induction D with
  | zero =>
    intro k t y h
    have h1 := ftree_mem h
    simp only [FTree]
    simpa using h1
  | succ D ih =>
    intro k t y h
    have e : D + 1 + k = (D + k) + 1 := by omega
    rw [e] at h
    simp only [FTree] at h
    obtain ⟨h1, h2, p, p', b, b', hb, hb', hp, hp'⟩ := h
    have e2 : t + k + D + 1 = t + (D + k) + 1 := by omega
    simp only [FTree]
    refine ⟨by rw [e2]; exact h1, by rw [e2]; exact h2, p, p', b, b', hb, hb', ih k t p hp, ih k t p' hp'⟩

theorem sep_lin {a a' : Site} {w : ZMod 2049} {i j : ℕ} (δ : ℤ)
    (hδ : δ = 512 ∨ δ = 1537 ∨ δ = 1536 ∨ δ = 2561 ∨ δ = 2560 ∨ δ = -512 ∨ δ = 513)
    (hi : i ≤ 510) (hj : j ≤ 510) (e : zc a = w + (i : ZMod 2049)) (e' : zc a' = w + (j : ZMod 2049))
    (hrel : zc a' = zc a + (δ : ZMod 2049)) : False := by
  have key : ((((j : ℤ) - i - δ : ℤ)) : ZMod 2049) = 0 := by
    push_cast
    linear_combination e - e' + hrel
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  omega

theorem disj_core {p p' : Site} (hr : AntiOff p p') {w : ZMod 2049} {i j : ℕ}
    (hi : i ≤ 510) (hj : j ≤ 510)
    (h1 : zc p = w + (i : ZMod 2049) ∨ zc (sh p) = w + (i : ZMod 2049))
    (h2 : zc p' = w + (j : ZMod 2049) ∨ zc (sh p') = w + (j : ZMod 2049)) : False := by
  rcases antiOff_zc hr with hr | hr | hr
  · rcases h1 with e | e <;> rcases h2 with e' | e'
    · exact sep_lin 512 (by norm_num) hi hj e e' (by push_cast; linear_combination hr)
    · exact sep_lin 1536 (by norm_num) hi hj e e' (by simp only [sh_zc]; push_cast; linear_combination hr)
    · exact sep_lin (-512) (by norm_num) hi hj e e' (by simp only [sh_zc]; push_cast; linear_combination hr)
    · exact sep_lin 512 (by norm_num) hi hj e e' (by simp only [sh_zc]; push_cast; linear_combination hr)
  · rcases h1 with e | e <;> rcases h2 with e' | e'
    · exact sep_lin 1537 (by norm_num) hi hj e e' (by push_cast; linear_combination hr)
    · exact sep_lin 2561 (by norm_num) hi hj e e' (by simp only [sh_zc]; push_cast; linear_combination hr)
    · exact sep_lin 513 (by norm_num) hi hj e e' (by simp only [sh_zc]; push_cast; linear_combination hr)
    · exact sep_lin 1537 (by norm_num) hi hj e e' (by simp only [sh_zc]; push_cast; linear_combination hr)
  · rcases h1 with e | e <;> rcases h2 with e' | e'
    · exact sep_lin 1536 (by norm_num) hi hj e e' (by push_cast; linear_combination hr)
    · exact sep_lin 2560 (by norm_num) hi hj e e' (by simp only [sh_zc]; push_cast; linear_combination hr)
    · exact sep_lin 512 (by norm_num) hi hj e e' (by simp only [sh_zc]; push_cast; linear_combination hr)
    · exact sep_lin 1536 (by norm_num) hi hj e e' (by simp only [sh_zc]; push_cast; linear_combination hr)

theorem ftree_leaves (Q : ℕ → Finset Site) (t : ℕ) :
    ∀ D : ℕ, D ≤ 8 → ∀ y : Site, FTree Q t D y →
      ∃ L : Finset Site, L ⊆ Q t ∧ 2 ^ D ≤ L.card ∧
        ∀ z ∈ L, (∃ j : ℕ, j ≤ cblk D ∧ zc y = 2 ^ D * zc z + (j : ZMod 2049)) ∨
          (∃ j : ℕ, j ≤ cblk D ∧ zc (sh y) = 2 ^ D * zc z + (j : ZMod 2049)) := by
  intro D
  induction D with
  | zero =>
    intro _ y h
    simp only [FTree] at h
    refine ⟨{y}, Finset.singleton_subset_iff.2 h.1, by simp, ?_⟩
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    exact Or.inl ⟨0, by simp [cblk], by simp⟩
  | succ D ih =>
    intro hD y h
    simp only [FTree] at h
    obtain ⟨hy, hsy, p, p', b, b', hb, hb', hp, hp'⟩ := h
    obtain ⟨Lp, hLp, hcp, hbp⟩ := ih (by omega) p hp
    obtain ⟨Lq, hLq, hcq, hbq⟩ := ih (by omega) p' hp'
    have hstep : step p' b' = sh (step p b) := by rw [hb, hb']
    have hoff : AntiOff p p' := by
      rcases antipodal_parent_offsets p p' b b' hstep with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    have hc510 : cblk D ≤ 510 := by
      unfold cblk
      have : 2 ^ (D + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdisj : Disjoint Lp Lq := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨i, hi, e1⟩ | ⟨i, hi, e1⟩ := hbp z hz <;>
        obtain ⟨j, hj, e2⟩ | ⟨j, hj, e2⟩ := hbq z hz'
      · exact disj_core hoff (w := 2 ^ D * zc z) (by omega) (by omega) (Or.inl e1) (Or.inl e2)
      · exact disj_core hoff (w := 2 ^ D * zc z) (by omega) (by omega) (Or.inl e1) (Or.inr e2)
      · exact disj_core hoff (w := 2 ^ D * zc z) (by omega) (by omega) (Or.inr e1) (Or.inl e2)
      · exact disj_core hoff (w := 2 ^ D * zc z) (by omega) (by omega) (Or.inr e1) (Or.inr e2)
    have h0 : (2049 : ZMod 2049) = 0 := by simpa using ZMod.natCast_self 2049
    have hb1 := Bool.toNat_le b
    have hb1' := Bool.toNat_le b'
    have hcs := cblk_succ D
    refine ⟨Lp ∪ Lq, Finset.union_subset hLp hLq, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj]
      have : 2 ^ (D + 1) = 2 * 2 ^ D := by ring
      omega
    · intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · rcases hbp z hz with ⟨j, hj, e⟩ | ⟨j, hj, e⟩
        · left
          refine ⟨2 * j + b.toNat, by omega, ?_⟩
          rw [← hb, step_zc, e]
          push_cast
          ring
        · left
          refine ⟨2 * j + b.toNat + 1, by omega, ?_⟩
          have sp := sh_zc p
          rw [← hb, step_zc]
          push_cast
          linear_combination 2 * e - 2 * sp - h0
      · rcases hbq z hz with ⟨j, hj, e⟩ | ⟨j, hj, e⟩
        · right
          refine ⟨2 * j + b'.toNat, by omega, ?_⟩
          rw [← hb', step_zc, e]
          push_cast
          ring
        · right
          refine ⟨2 * j + b'.toNat + 1, by omega, ?_⟩
          have sp := sh_zc p'
          rw [← hb', step_zc]
          push_cast
          linear_combination 2 * e - 2 * sp - h0

theorem ftree_truncated_count {Q : ℕ → Finset Site} {t D : ℕ} {y : Site} (h : FTree Q t D y) :
    ∃ L : Finset Site, L ⊆ Q (t + (D - min D 8)) ∧ 2 ^ (min D 8) ≤ L.card := by
  have e : D = min D 8 + (D - min D 8) := by omega
  have h' : FTree Q t (min D 8 + (D - min D 8)) y := by rw [← e]; exact h
  have h2 := ftree_truncate (min D 8) (D - min D 8) t y h'
  obtain ⟨L, hL, hc, _⟩ := ftree_leaves Q (t + (D - min D 8)) (min D 8) (by omega) y h2
  exact ⟨L, hL, hc⟩

#print axioms ftree_leaves
#print axioms ftree_truncated_count
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
