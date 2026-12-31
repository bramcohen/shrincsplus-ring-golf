import Alias29ContactsIntervals
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
theorem mem_band (b L r x : ℕ) : x ∈ band b L r ↔ (b ≤ x ∧ x < b + L) ∧ x % 2049 = r := by
 simp only [band, mem_filter, mem_Ico]
attribute [local irreducible] band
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
theorem fwd_even (c b L s : ℕ) (hc : c ≤ 1) (hb : 1 ≤ b) (h1 : 2 * b - c ≤ s)
 (h2 : s < 2 * b - c + 2 * L) (hp : (s + c) % 2 = 0) :
 (b ≤ (s + c) / 2 ∧ (s + c) / 2 < b + L) ∧ 1 ≤ (s + c) / 2 ∧
  2 * ((s + c) / 2) - c = s := by omega
theorem fwd_odd (c b L s : ℕ) (hc : c ≤ 1) (hb : 1 ≤ b) (h1 : 2 * b - c ≤ s)
 (h2 : s < 2 * b - c + 2 * L) (hp : ¬ (s + c) % 2 = 0) :
 (b ≤ (s + c - 1) / 2 ∧ (s + c - 1) / 2 < b + L) ∧ 1 ≤ (s + c - 1) / 2 ∧
  2 * ((s + c - 1) / 2) + 1 - c = s := by omega
theorem bwd_even (c b L t : ℕ) (hc : c ≤ 1) (hb : 1 ≤ b) (h1 : b ≤ t) (h2 : t < b + L) :
 (2 * b - c ≤ 2 * t - c ∧ 2 * t - c < 2 * b - c + 2 * L) ∧ 1 ≤ t := by omega
theorem bwd_odd (c b L t : ℕ) (hc : c ≤ 1) (hb : 1 ≤ b) (h1 : b ≤ t) (h2 : t < b + L) :
 (2 * b - c ≤ 2 * t + 1 - c ∧ 2 * t + 1 - c < 2 * b - c + 2 * L) ∧ 1 ≤ t := by omega
theorem doubleBand (c b L r : ℕ) (hc : c ≤ 1) (hb : 1 ≤ b) (hr : r < 2049) :
  (band (2 * b - c) (2 * L) r).card =
   (band b L ((1025 * (r + c)) % 2049)).card +
    (band b L ((1025 * (r + c + 2048)) % 2049)).card := by
 have hsplit : band (2 * b - c) (2 * L) r =
   (band b L ((1025 * (r + c)) % 2049)).image (fun t => 2 * t - c) ∪
    (band b L ((1025 * (r + c + 2048)) % 2049)).image (fun t => 2 * t + 1 - c) := by
  ext s
  simp only [mem_band, mem_union, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hp : (s + c) % 2 = 0
    · obtain ⟨hr1, ht, hs⟩ := fwd_even c b L s hc hb h1 h2 hp
      exact Or.inl ⟨(s + c) / 2, ⟨hr1,
       (res_even c ((s + c) / 2) r hc ht hr).mp (by rw [hs]; exact h3)⟩, hs⟩
    · obtain ⟨hr1, ht, hs⟩ := fwd_odd c b L s hc hb h1 h2 hp
      exact Or.inr ⟨(s + c - 1) / 2, ⟨hr1,
       (res_odd c ((s + c - 1) / 2) r hc ht hr).mp (by rw [hs]; exact h3)⟩, hs⟩
  · rintro (⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ | ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
    · obtain ⟨hr1, ht⟩ := bwd_even c b L t hc hb h1 h2
      exact ⟨hr1, (res_even c t r hc ht hr).mpr h3⟩
    · obtain ⟨hr1, ht⟩ := bwd_odd c b L t hc hb h1 h2
      exact ⟨hr1, (res_odd c t r hc ht hr).mpr h3⟩
 have hdisj : Disjoint ((band b L ((1025 * (r + c)) % 2049)).image (fun t => 2 * t - c))
   ((band b L ((1025 * (r + c + 2048)) % 2049)).image (fun t => 2 * t + 1 - c)) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  obtain ⟨t, ht, rfl⟩ := mem_image.mp h1
  obtain ⟨u, _, e⟩ := mem_image.mp h2
  have ht1 := ((mem_band _ _ _ _).mp ht).1.1
  exact par_ne c b t u hc hb ht1 e.symm
 have hinj1 : Set.InjOn (fun t => 2 * t - c)
   (band b L ((1025 * (r + c)) % 2049) : Set ℕ) := by
  intro x hx y hy e
  have hx1 := ((mem_band _ _ _ _).mp (mem_coe.mp hx)).1.1
  have hy1 := ((mem_band _ _ _ _).mp (mem_coe.mp hy)).1.1
  exact inj_even c b x y hc hb hx1 hy1 e
 have hinj2 : Set.InjOn (fun t => 2 * t + 1 - c)
   (band b L ((1025 * (r + c + 2048)) % 2049) : Set ℕ) := by
  intro x hx y hy e
  have hx1 := ((mem_band _ _ _ _).mp (mem_coe.mp hx)).1.1
  have hy1 := ((mem_band _ _ _ _).mp (mem_coe.mp hy)).1.1
  exact inj_odd c b x y hc hb hx1 hy1 e
 rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injOn hinj1, card_image_of_injOn hinj2]
#print axioms doubleBand
end Short2755.Primary.RootGame.Alias29.Reentry
