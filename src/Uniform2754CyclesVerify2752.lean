import Mathlib.Tactic.Linarith

/-! CHECKLIST 3.4, `Cycles.verification` restated for another layout.  The hypotheses of
`Alias29.Cycles.verification` (`Alias29Cycles:95`) are `core ≤ R`, `root ≤ 4 + a + b`,
`ht ≤ L0+L1+L2+L3 + F - a - b` with `a, b ≤ 1`.  Here the root slack is an explicit parameter
`ρ` (`ρ = a + b` is the old theorem, `ρ = 0` the reading of the model), the four layer sums,
the fixed terms and the cycle term are parameters, and nothing in the general statement fixes
a candidate figure.  The instances at the end carry the numbers. -/
namespace Uniform2754.Cycles
set_option autoImplicit false

/-- Blocks of one verification: `1 + core + root + ht`. -/
def blocks (core root ht : ℕ) : ℕ := 1 + core + root + ht

/-- The block bound with the root slack `ρ`: the leaf-weight indicators `a`, `b` come off the
hypertree term and `ρ` goes onto the root term. -/
theorem blocks_le {R F L0 L1 L2 L3 a b ρ core root ht : ℕ}
    (hc : core ≤ R) (hr : root ≤ 4 + ρ) (hh : ht + a + b ≤ L0 + L1 + L2 + L3 + F) :
    blocks core root ht + a + b ≤ L0 + L1 + L2 + L3 + (1 + R + 4 + F) + ρ := by
  unfold blocks
  omega

/-- The cycle bound in the same shape, with the ordinary-cycle term `ver` a parameter. -/
theorem cycles_le {R F L0 L1 L2 L3 a b ρ core root ht ordinary ver : ℕ}
    (hc : core ≤ R) (hr : root ≤ 4 + ρ) (hh : ht + a + b ≤ L0 + L1 + L2 + L3 + F)
    (ho : ordinary ≤ ver) :
    130 * (blocks core root ht + a + b) + ordinary ≤
      130 * (L0 + L1 + L2 + L3 + (1 + R + 4 + F) + ρ) + ver := by
  have h := blocks_le (a := a) (b := b) hc hr hh
  omega

/-- The old theorem's shape: `ρ = a + b` gives `blocks ≤ L0 + L1 + L2 + L3 + (1 + R + 4 + F)`. -/
theorem blocks_le_old {R F L0 L1 L2 L3 a b core root ht : ℕ}
    (hc : core ≤ R) (hr : root ≤ 4 + a + b) (hh : ht + a + b ≤ L0 + L1 + L2 + L3 + F) :
    blocks core root ht ≤ L0 + L1 + L2 + L3 + (1 + R + 4 + F) := by
  have h := blocks_le (a := a) (b := b) (ρ := a + b) (root := root) hc (by omega) hh
  omega

/-! ### Instance at the layer sums 435, 396, 434, 397 (two layers with leaf weight 1),
core bound 544 and fixed hypertree terms 48 -/

/-- `ρ = 0`: at most 2,257 blocks. -/
theorem blocks_2257 {core root ht : ℕ} (hc : core ≤ 544) (hr : root ≤ 4)
    (hh : ht + 1 + 1 ≤ 435 + 396 + 434 + 397 + 48) : blocks core root ht ≤ 2257 := by
  have h := blocks_le (a := 1) (b := 1) (ρ := 0) (L0 := 435) (L1 := 396) (L2 := 434) (L3 := 397)
    (F := 48) hc hr hh
  omega

theorem compression_2257 : 5024 * 2257 ≤ 4121 * 2752 := by norm_num

theorem compression_of_blocks {core root ht : ℕ} (hc : core ≤ 544) (hr : root ≤ 4)
    (hh : ht + 1 + 1 ≤ 435 + 396 + 434 + 397 + 48) : 5024 * blocks core root ht ≤ 4121 * 2752 := by
  have h := blocks_2257 hc hr hh
  omega

/-- The cycle total at `ρ = 0`, when the fixed cycle term is at most 256,990. -/
theorem cycles_550400 {core root ht ordinary : ℕ} (hc : core ≤ 544) (hr : root ≤ 4)
    (hh : ht + 1 + 1 ≤ 435 + 396 + 434 + 397 + 48) (ho : ordinary ≤ 256990) :
    130 * blocks core root ht + ordinary ≤ 200 * 2752 := by
  have h := blocks_2257 hc hr hh
  omega

/-- `ρ = a + b = 2`, the old root bound: 2,259 blocks are allowed and exceed the compression
limit by 8,224.  The witness meets every hypothesis of the old theorem at these layer sums. -/
theorem old_root_exceeds :
    ∃ core root ht : ℕ, core ≤ 544 ∧ root ≤ 4 + 1 + 1 ∧
      ht + 1 + 1 ≤ 435 + 396 + 434 + 397 + 48 ∧ blocks core root ht = 2259 ∧
      4121 * 2752 < 5024 * blocks core root ht ∧ 5024 * 2259 - 4121 * 2752 = 8224 :=
  ⟨544, 6, 1708, by norm_num, by norm_num, by norm_num, by norm_num [blocks], by
    norm_num [blocks], by norm_num⟩

end Uniform2754.Cycles
