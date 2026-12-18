import DirectTable
namespace Short2755.Primary.Headroom
set_option maxHeartbeats 3000000
def credit (u : ℕ) : ℚ := if u = 16 then 1814 else 1871
def aliasCount (u : ℕ) : ℚ := if u = 16 then 15 else 45
def repeats : ℚ := 10*(8*(12/512) + 7*(26/4096) + 21*(10/2048))
def aliasLoss : ℚ := 16/512 + 26/4096 + 7*(10/2048)

-- All masses are in units of 1/2048. Raw is the slab upper measure.
theorem prepay {u : ℕ} (hu : u = 16 ∨ u = 32)
    {raw same externalMass diffuse : ℚ}
    (uniform : raw ≤ 2049 - 111 + repeats)
    (owner : (2048-8-110)/(u:ℚ) ≤ same)
    (external : 8*aliasCount u/(u:ℚ)*(1-aliasLoss) ≤ externalMass)
    (partition : diffuse + same + externalMass ≤ raw) :
    diffuse ≤ credit u := by
  rcases hu with rfl|rfl <;>
    norm_num [credit,repeats,aliasCount,aliasLoss] at * <;> linarith

theorem valid {u : ℕ} (hu : u = 16 ∨ u = 32) :
    0 < credit u ∧ credit u ≤ 2048 ∧
    (1:ℚ)/512 ≤ 32/(8*credit u) ∧
    (1:ℚ)/1024 ≤ 16/(8*credit u) ∧
    (1:ℚ)/8192 ≤ 2/(8*credit u) := by
  rcases hu with rfl|rfl <;> decide +kernel
#print axioms prepay
#print axioms valid
end Short2755.Primary.Headroom
