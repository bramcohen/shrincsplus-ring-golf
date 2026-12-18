import Uniform2754HighCarrierWTable
/-!
The carrier mass table `W`, tight form (danieljperry-c1, replacing the loose `W` of
`Uniform2754HighCarrierWTable.lean` for pricing; that one stays as a sound but unbooked lemma).

Brandt priced the loose table and it fails every carrier cell: a census that the rolling step
returns to itself gives `F_s(z) ≥ (W · B!)^k F_36(z)`, so a constant ceiling of `324/5` grows like
`64.8 ^ k` (`Uniform2754CarrierWPrice.md`, d1high).  The dominant error was mine: a strip records
its two ribbons as **sorted** lists, i.e. as multisets, and bounding the sum over strips by the sum
over lane assignments overcounts by up to `k! · fresh!`.

Summing over multisets instead gives the complete homogeneous symmetric polynomial of the run
weights, `hCoef ws m = ∑_{multisets of size m} ∏ w`, which is `[z^m] ∏_r (1 - w_r z)⁻¹`.  Every run
weight is at most `1/2`, so it decays geometrically where the old bound was flat:

| `m` | 2 | 4 | 8 | 12 | 20 | 28 |
|---|---|---|---|---|---|---|
| `hCoef startRunWeights m` | 0.668 | 0.204 | 0.01355 | 8.50e-4 | 3.32e-6 | 1.30e-8 |
| old `startWeight ^ m` | 1 | 1 | 1 | 1 | 1 | 1 |

and on the fresh side `hCoef freshRunWeights f / f !` peaks at `9.64` (`f = 2`) against `64.8`, then
falls: `0.235` at `f = 6`, `5.88e-3` at `f = 8`.  On a return-to-same-census shape `fresh = 0`, so
the table is `hCoef startRunWeights k` alone, at most `1` for `k ≥ 2` and falling like `2^-k`: the
`64.8 ^ k` growth is gone.

The remaining factor is the `B!` of the marked lanes, which needs the two factors the loose bound
threw away, `1 / perm (stType (Bin.sheet g d b))` and the `markPart` product.  Those live on the
carrier side, so here they are the parameter `trim`, and `Uniform2754HighCarrierW.md` states what
`MassByRuns` and `RunsByStrips` must become.  `wTight` is the table; once `trim` is pinned (three
questions out to clyde-highdeep) it becomes a closed form again.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Coins.Account
namespace CarrierW

open Finset

/-- `hCoef ws m = ∑` over multisets of size `m` from `ws` of the product, i.e. the complete
homogeneous symmetric polynomial: `[z^m] ∏_{w ∈ ws} (1 - w z)⁻¹`. -/
def hCoef : List ℚ → ℕ → ℚ
  | [], m => if m = 0 then 1 else 0
  | w :: ws, m => ∑ t ∈ range (m + 1), w ^ t * hCoef ws (m - t)

theorem hCoef_zero : ∀ ws : List ℚ, hCoef ws 0 = 1
  | [] => by simp [hCoef]
  | w :: ws => by
    show ∑ t ∈ range (0 + 1), w ^ t * hCoef ws (0 - t) = 1
    simp only [zero_add, sum_range_one, pow_zero, one_mul, Nat.zero_sub]
    exact hCoef_zero ws

theorem hCoef_nonneg : ∀ (ws : List ℚ), (∀ w ∈ ws, 0 ≤ w) → ∀ m, 0 ≤ hCoef ws m
  | [], _, m => by unfold hCoef; split <;> norm_num
  | w :: ws, h, m => by
    unfold hCoef
    refine sum_nonneg fun t _ => mul_nonneg (pow_nonneg (h w List.mem_cons_self) t) ?_
    exact hCoef_nonneg ws (fun v hv => h v (List.mem_cons_of_mem _ hv)) _

/-- The `runPart` weights of the runs that start a block, and of the fresh ones. -/
def startRunWeights : List ℚ := startRuns.map runPart

def freshRunWeights : List ℚ := freshRuns.map runPart

theorem runPart_nonneg (r : Run) : 0 ≤ runPart r := by
  unfold runPart
  split
  · norm_num
  · positivity

theorem startRunWeights_nonneg : ∀ w ∈ startRunWeights, 0 ≤ w := by
  intro w h
  simp only [startRunWeights, List.mem_map] at h
  obtain ⟨r, _, rfl⟩ := h
  exact runPart_nonneg r

theorem freshRunWeights_nonneg : ∀ w ∈ freshRunWeights, 0 ≤ w := by
  intro w h
  simp only [freshRunWeights, List.mem_map] at h
  obtain ⟨r, _, rfl⟩ := h
  exact runPart_nonneg r

/-- **The tight table**, with the mark-side factor `trim` left as a parameter. -/
def wTight (trim : Shape → ℚ) (n _d pload : ℕ) (σ : Shape) : ℚ :=
  if pload ≤ n ∧ σ.2.2.1 ≤ σ.1 + σ.2.1 ∧ σ.2.2.2.2.1 ≤ σ.2.2.2.1 ∧ σ.2.2.2.2.2 ≤ σ.2.2.2.1 then
    hCoef startRunWeights σ.1 * hCoef freshRunWeights σ.2.1 / (σ.2.1).factorial * trim σ
  else 0

theorem wTight_nonneg (trim : Shape → ℚ) (ht : ∀ σ, 0 ≤ trim σ) (n d pload : ℕ) (σ : Shape) :
    0 ≤ wTight trim n d pload σ := by
  unfold wTight
  split_ifs with h
  · have a := hCoef_nonneg startRunWeights startRunWeights_nonneg σ.1
    have b := hCoef_nonneg freshRunWeights freshRunWeights_nonneg σ.2.1
    have c := ht σ
    positivity
  · exact le_rfl

/-- At a return-to-same-census shape there are no fresh lanes, so the table is the start factor
times `trim`, with no `6 ^ fresh` left. -/
theorem wTight_return (trim : Shape → ℚ) (n d pload : ℕ) (σ : Shape) (hf : σ.2.1 = 0)
    (h : pload ≤ n ∧ σ.2.2.1 ≤ σ.1 + σ.2.1 ∧ σ.2.2.2.2.1 ≤ σ.2.2.2.1 ∧ σ.2.2.2.2.2 ≤ σ.2.2.2.1) :
    wTight trim n d pload σ = hCoef startRunWeights σ.1 * trim σ := by
  unfold wTight
  rw [if_pos h, hf, hCoef_zero]
  norm_num

#print axioms hCoef_nonneg
#print axioms wTight_nonneg
#print axioms wTight_return

end CarrierW
end Coins.Account
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
