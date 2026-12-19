import Uniform2754HighSourceOrderedEventOrdFreeRoots
/-!
Root-type free runs do not chain (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

Coordinates as in `Geo`: `path (a+1) = step (path a) (bit a)`, `rt path bit a` is the root of date `a + 1`.  Take date `s = a + 2`: the root of date `s - 1` is `r1 = rt path bit a`,
the root of date `s` is `r = rt path bit (a + 1)`; `step r1 c` is a kid of `r1` at date `s`.  A root-type free run at `s + 1` has a pin parent `p'` of date `s` with
`AntiOff r p'` or `AntiOff p' r` (OrdFreeRoots).  For this to continue (p' in a free run of date `s` containing the kid `k = step r1 c` or its antipode `k' = sh k`),
one interval of the run must contain both `p'` and `k'`.
`root_chain_far` : for every `y` and `m <= 507` the interval `avIvl y m` does NOT contain both `p'` and `k'` (so such a run has length `>= 508`).
`far_core` : the integer arithmetic (omega); the case split is by `B0 = (bit a).toNat`, `B1 = (bit (a+1)).toNat`, `C = c.toNat`, the offset, and `k' = k` or `sh k`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem far_core (i j m : ℕ) (hm : m ≤ 507) (hi : i < m) (hj : j < m) (B0 B1 C : ℕ)
    (hB0 : B0 ≤ 1) (hB1 : B1 ≤ 1) (hC : C ≤ 1) (so ka : ℤ)
    (hso : so = 512 ∨ so = 1537 ∨ so = 1536 ∨ so = -512 ∨ so = -1537 ∨ so = -1536)
    (hka : ka = 0 ∨ ka = 1)
    (hd : ((2049 : ℕ) : ℤ) ∣ (i : ℤ) - j - (-1 - (B1 : ℤ) + 4 * (B0 : ℤ) - (C : ℤ) + so - 1024 * ka)) :
    False := by
  obtain ⟨k, hk⟩ := hd
  push_cast at hk
  have hk1 : -2 ≤ k := by omega
  have hk2 : k ≤ 2 := by omega
  interval_cases B0 <;> interval_cases B1 <;> interval_cases C <;>
  rcases hso with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hka with rfl | rfl <;>
  interval_cases k <;> omega

theorem not_toNat_zmod (b : Bool) : (((!b).toNat : ℕ) : ZMod 2049) = 1 - ((b.toNat : ℕ) : ZMod 2049) := by
  cases b <;> simp

theorem antiOff_zc {p p' : Site} (h : AntiOff p p') :
    zc p' = zc p + 512 ∨ zc p' = zc p + 1537 ∨ zc p' = zc p + 1536 := by
  rcases h with h | h | h
  · left
    show (p'.val : ZMod 2049) = (p.val : ZMod 2049) + 512
    rw [h, ZMod.natCast_mod]
    simp
  · right; left
    show (p'.val : ZMod 2049) = (p.val : ZMod 2049) + 1537
    rw [h, ZMod.natCast_mod]
    simp
  · right; right
    show (p'.val : ZMod 2049) = (p.val : ZMod 2049) + 1536
    rw [h, ZMod.natCast_mod]
    simp

theorem off_zc {r p' : Site} (h : AntiOff r p' ∨ AntiOff p' r) :
    ∃ so : ℤ, (so = 512 ∨ so = 1537 ∨ so = 1536 ∨ so = -512 ∨ so = -1537 ∨ so = -1536) ∧
      zc p' = zc r + (so : ZMod 2049) := by
  rcases h with h | h
  · rcases antiOff_zc h with e | e | e
    · exact ⟨512, by norm_num, by simpa using e⟩
    · exact ⟨1537, by norm_num, by simpa using e⟩
    · exact ⟨1536, by norm_num, by simpa using e⟩
  · rcases antiOff_zc h with e | e | e
    · exact ⟨-512, by norm_num, by push_cast; linear_combination -e⟩
    · exact ⟨-1537, by norm_num, by push_cast; linear_combination -e⟩
    · exact ⟨-1536, by norm_num, by push_cast; linear_combination -e⟩

theorem kap_zc {k k' : Site} (h : k' = k ∨ k' = sh k) :
    ∃ ka : ℤ, (ka = 0 ∨ ka = 1) ∧ zc k' = zc k + 1024 * (ka : ZMod 2049) := by
  rcases h with h | h
  · exact ⟨0, Or.inl rfl, by rw [h]; simp⟩
  · exact ⟨1, Or.inr rfl, by rw [h, sh_zc]; simp⟩

theorem root_chain_far (path : ℕ → Site) (bit : ℕ → Bool)
    (hp : ∀ a, path (a + 1) = step (path a) (bit a)) (a : ℕ) (c : Bool) (p' k' : Site)
    (hoff : AntiOff (rt path bit (a + 1)) p' ∨ AntiOff p' (rt path bit (a + 1)))
    (hk : k' = step (rt path bit a) c ∨ k' = sh (step (rt path bit a) c))
    (y : Site) (m : ℕ) (hm : m ≤ 507) : ¬ (p' ∈ avIvl y m ∧ k' ∈ avIvl y m) := by
  rintro ⟨h1, h2⟩
  obtain ⟨i, hi, hv1⟩ := mem_avIvl.1 h1
  obtain ⟨j, hj, hv2⟩ := mem_avIvl.1 h2
  have hP : zc p' = zc y + (i : ZMod 2049) := by
    show (p'.val : ZMod 2049) = (y.val : ZMod 2049) + (i : ZMod 2049)
    rw [hv1, ZMod.natCast_mod]
    simp
  have hK : zc k' = zc y + (j : ZMod 2049) := by
    show (k'.val : ZMod 2049) = (y.val : ZMod 2049) + (j : ZMod 2049)
    rw [hv2, ZMod.natCast_mod]
    simp
  obtain ⟨so, hso, hOff⟩ := off_zc hoff
  obtain ⟨ka, hka, hKap⟩ := kap_zc hk
  have hRa : zc (rt path bit a) = 2 * zc (path a) + (1 - ((bit a).toNat : ZMod 2049)) := by
    have := step_zc (path a) (!bit a)
    rw [not_toNat_zmod] at this
    exact this
  have hPa : zc (path (a + 1)) = 2 * zc (path a) + ((bit a).toNat : ZMod 2049) := by
    rw [hp a]
    exact step_zc (path a) (bit a)
  have hRb : zc (rt path bit (a + 1)) = 2 * zc (path (a + 1)) + (1 - ((bit (a + 1)).toNat : ZMod 2049)) := by
    have := step_zc (path (a + 1)) (!bit (a + 1))
    rw [not_toNat_zmod] at this
    exact this
  have hKk : zc (step (rt path bit a) c) = 2 * zc (rt path bit a) + (c.toNat : ZMod 2049) :=
    step_zc (rt path bit a) c
  have key : ((((i : ℤ) - j - (-1 - (((bit (a + 1)).toNat : ℕ) : ℤ) + 4 * (((bit a).toNat : ℕ) : ℤ)
      - ((c.toNat : ℕ) : ℤ) + so - 1024 * ka) : ℤ)) : ZMod 2049) = 0 := by
    push_cast
    linear_combination hOff - hKap + hRb - hKk - 2 * hRa + 2 * hPa - hP + hK
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp key
  exact far_core i j m hm hi hj (bit a).toNat (bit (a + 1)).toNat c.toNat (Bool.toNat_le _) (Bool.toNat_le _)
    (Bool.toNat_le _) so ka hso hka hd

#print axioms root_chain_far
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
