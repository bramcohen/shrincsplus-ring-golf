import Alias29ContactsIntervals

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): first step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the propagation `U_c`, "a cyclic interval of length L transported once covers 2L consecutive residues").
Statement first. `doubleBand`: for `c ≤ 1`, `1 ≤ b` and `r < 2049`, the number of `t ∈ [2b - c, 2b - c + 2L)` with
`t ≡ r (mod 2049)` equals the number of `t ∈ [b, b + L)` with `t ≡ 1025 (r + c)` plus the number with
`t ≡ 1025 (r + c + 2048)`: the two parents of residue `r` under the maps `t ↦ 2t - c` and `t ↦ 2t + 1 - c`
(`1025 = 2⁻¹ mod 2049`). The hypotheses are jointly satisfiable (any `c ∈ {0,1}`, `b ≥ 1`, any `L`, `r < 2049`).
The residue arithmetic is split into the small lemmas `res_even`, `res_odd`; the rest is linear. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem res_even (c t r : ℕ) (hc : c ≤ 1) (ht : 1 ≤ t) (hr : r < 2049) :
    (2 * t - c) % 2049 = r ↔ t % 2049 = (1025 * (r + c)) % 2049 := by
  constructor <;> intro h <;> omega

theorem res_odd (c t r : ℕ) (hc : c ≤ 1) (ht : 1 ≤ t) (hr : r < 2049) :
    (2 * t + 1 - c) % 2049 = r ↔ t % 2049 = (1025 * (r + c + 2048)) % 2049 := by
  constructor <;> intro h <;> omega

theorem inj_even (c b x y : ℕ) (hc : c ≤ 1) (hb : 1 ≤ b) (hx : b ≤ x) (hy : b ≤ y)
    (e : 2 * x - c = 2 * y - c) : x = y := by omega

theorem inj_odd (c b x y : ℕ) (hc : c ≤ 1) (hb : 1 ≤ b) (hx : b ≤ x) (hy : b ≤ y)
    (e : 2 * x + 1 - c = 2 * y + 1 - c) : x = y := by omega

theorem par_ne (c b t u : ℕ) (hc : c ≤ 1) (hb : 1 ≤ b) (ht : b ≤ t)
    (e : 2 * t - c = 2 * u + 1 - c) : False := by omega

theorem doubleBand (c b L r : ℕ) (hc : c ≤ 1) (hb : 1 ≤ b) (hr : r < 2049) :
    (band (2 * b - c) (2 * L) r).card =
      (band b L ((1025 * (r + c)) % 2049)).card +
        (band b L ((1025 * (r + c + 2048)) % 2049)).card := by
  have hsplit : band (2 * b - c) (2 * L) r =
      (band b L ((1025 * (r + c)) % 2049)).image (fun t => 2 * t - c) ∪
        (band b L ((1025 * (r + c + 2048)) % 2049)).image (fun t => 2 * t + 1 - c) := by
    ext s
    simp only [band, mem_filter, mem_Ico, mem_union, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hp : (s + c) % 2 = 0
      · left
        have hs : 2 * ((s + c) / 2) - c = s := by omega
        refine ⟨(s + c) / 2, ⟨⟨by omega, by omega⟩, ?_⟩, hs⟩
        exact (res_even c ((s + c) / 2) r hc (by omega) hr).mp (by rw [hs]; exact h3)
      · right
        have hs : 2 * ((s + c - 1) / 2) + 1 - c = s := by omega
        refine ⟨(s + c - 1) / 2, ⟨⟨by omega, by omega⟩, ?_⟩, hs⟩
        exact (res_odd c ((s + c - 1) / 2) r hc (by omega) hr).mp (by rw [hs]; exact h3)
    · rintro (⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ | ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, (res_even c t r hc (by omega) hr).mpr h3⟩
      · exact ⟨⟨by omega, by omega⟩, (res_odd c t r hc (by omega) hr).mpr h3⟩
  have hdisj : Disjoint ((band b L ((1025 * (r + c)) % 2049)).image (fun t => 2 * t - c))
      ((band b L ((1025 * (r + c + 2048)) % 2049)).image (fun t => 2 * t + 1 - c)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h1
    obtain ⟨u, _, e⟩ := mem_image.mp h2
    have ht1 := (mem_Ico.mp (mem_filter.mp ht).1).1
    exact par_ne c b t u hc hb ht1 e.symm
  have hinj1 : Set.InjOn (fun t => 2 * t - c)
      (band b L ((1025 * (r + c)) % 2049) : Set ℕ) := by
    intro x hx y hy e
    have hx1 := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hx)).1).1
    have hy1 := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hy)).1).1
    exact inj_even c b x y hc hb hx1 hy1 e
  have hinj2 : Set.InjOn (fun t => 2 * t + 1 - c)
      (band b L ((1025 * (r + c + 2048)) % 2049) : Set ℕ) := by
    intro x hx y hy e
    have hx1 := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hx)).1).1
    have hy1 := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hy)).1).1
    exact inj_odd c b x y hc hb hx1 hy1 e
  rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injOn hinj1, card_image_of_injOn hinj2]

#print axioms doubleBand
end Short2755.Primary.RootGame.Alias29.Reentry
