import Alias29ContactsIntervals

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): first step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the propagation `U_c`, "a cyclic interval of length L transported once covers 2L consecutive residues").
Statement first. `doubleBand`: for `c ≤ 1` and `1 ≤ b`, the number of `t ∈ [2b - c, 2b - c + 2L)` with
`t ≡ r (mod 2049)` equals the number of `t ∈ [b, b + L)` with `t ≡ 1025 (r + c)` plus the number with
`t ≡ 1025 (r + c + 2048)`: the two parents of residue `r` under the maps `t ↦ 2t - c` and `t ↦ 2t + 1 - c`
(`1025 = 2⁻¹ mod 2049`). The hypotheses are jointly satisfiable (any `c ∈ {0,1}`, `b ≥ 1`, any `L`, `r`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem doubleBand (c b L r : ℕ) (hc : c ≤ 1) (hb : 1 ≤ b) :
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
        exact ⟨(s + c) / 2, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · right
        exact ⟨(s + c - 1) / 2, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · rintro (⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ | ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint ((band b L ((1025 * (r + c)) % 2049)).image (fun t => 2 * t - c))
      ((band b L ((1025 * (r + c + 2048)) % 2049)).image (fun t => 2 * t + 1 - c)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [band, mem_image, mem_filter, mem_Ico] at h1 h2
    obtain ⟨t, ⟨⟨a1, a2⟩, a3⟩, rfl⟩ := h1
    obtain ⟨u, ⟨⟨b1, b2⟩, b3⟩, e⟩ := h2
    omega
  have hinj1 : Set.InjOn (fun t => 2 * t - c)
      (band b L ((1025 * (r + c)) % 2049) : Set ℕ) := by
    intro x hx y hy e
    simp only [band, coe_filter, mem_Ico, Set.mem_setOf_eq] at hx hy
    dsimp only at e
    omega
  have hinj2 : Set.InjOn (fun t => 2 * t + 1 - c)
      (band b L ((1025 * (r + c + 2048)) % 2049) : Set ℕ) := by
    intro x hx y hy e
    simp only [band, coe_filter, mem_Ico, Set.mem_setOf_eq] at hx hy
    dsimp only at e
    omega
  rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injOn hinj1, card_image_of_injOn hinj2]

#print axioms doubleBand
end Short2755.Primary.RootGame.Alias29.Reentry
