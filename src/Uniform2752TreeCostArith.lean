import Uniform2752LowerChain3

/-! Statement and proofs; built by the lead before landing.

The cost side of `Second` (Uniform2752SignAssembly): the arithmetic of point (b) of that header, and the numerals of the search.

* `LayerCost B Y c`: `c.calls ≤ c.blocks ∧ c.blocks ≤ B ∧ c.cycles ≤ 130 * c.blocks + Y`.
* `treeCost_one / two / three`: from a prefix `p` with no blocks and no calls and `LayerCost` records of one, two or three layers, `TreeCost (p.add (c₀.add (c₁.add c₂)))` (`TreeCost`, Alias29Attempt 15:
  `calls ≤ blocks ≤ 5798309`, `cycles ≤ 130 * blocks + 785376754`) follows from `B 0 + B 1 + B 2 ≤ 5798309` and `p.cycles + Y 0 + Y 1 + Y 2 ≤ 785376754` (the sums of the layers present). These are the three result clauses of `ChainHyps''`
  (a miss at layer 0, 1, 2 and the win: one, two, three layers) with the entry run `p = (k0, c0, 0, 0)`.
* `layerCost_of_search`: `MsUPost`'s `Cost cst K b` (Alias29PkCalls 84: `cycles ≤ 130 * blocks + K ∧ blocks = b ∧ calls = b`) gives `LayerCost b K cst`; `layerCost_add`: a run that adds cycles and no blocks or calls
  (the call run and the return run of `lower_layer4`, whose cycle bounds are `cycC` and `cycR`) raises `Y` by its cycles.

**Numerals** (`MsUPost`: `Cost cst (msCyc l + PC * mTop l) (mTop l + (htShape l).hard)`): `Bl l := mTop l + (htShape l).hard`, `Yl l := msCyc l + PC * mTop l`.
`mTop = 898520, 1064219, 1328199` and `msCyc = 78818400, 96467182, 94139314` for `l = 0, 1, 2`, `PC = 100`, so `Yl = 168670400, 202889082, 226959214`, `Yl 0 + Yl 1 + Yl 2 = 598518696` (`yl_sum`, proved).
Against `785376754` this leaves `186858058` cycles for the three call runs, the three return runs, the entry run `p.cycles` and all the `ht_sign` / `ht_tree` code between the searches.
`mTop 0 + mTop 1 + mTop 2 = 3290938` (`mtop_sum`, proved), which leaves `2507371` of `5798309` blocks for `hard 0 + hard 1 + hard 2` and the hashes of the code around the searches. `blocks_sum` proves `Bl 0 + Bl 1 + Bl 2 ≤ 5798309`
by `decide +kernel` (the `hard` numerals come from `htShape`, which reduces: `hard3` for layer 3 does).

**Joint satisfiability.** The lemmas are implications between arithmetic facts about arbitrary `ExecCost` values; the numerals are those of the image on main (`mTop`, `msCyc`, `PC` are definitions in Alias29SrContext). -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Digest Hot Loop Retry

/-- The cost record of one layer. -/
def LayerCost (B Y : Nat) (c : ExecCost) : Prop :=
  c.calls ≤ c.blocks ∧ c.blocks ≤ B ∧ c.cycles ≤ 130 * c.blocks + Y

theorem treeCost_one {p c₀ : ExecCost} {B₀ Y₀ : Nat} (hp : p.blocks = 0 ∧ p.calls = 0)
    (h₀ : LayerCost B₀ Y₀ c₀) (hB : B₀ ≤ 5798309) (hY : p.cycles + Y₀ ≤ 785376754) :
    TreeCost (p.add c₀) := by
  obtain ⟨p1, p2⟩ := hp
  obtain ⟨a₀, b₀, d₀⟩ := h₀
  unfold TreeCost
  simp only [ExecCost.add]
  omega

theorem treeCost_two {p c₀ c₁ : ExecCost} {B₀ B₁ Y₀ Y₁ : Nat} (hp : p.blocks = 0 ∧ p.calls = 0)
    (h₀ : LayerCost B₀ Y₀ c₀) (h₁ : LayerCost B₁ Y₁ c₁)
    (hB : B₀ + B₁ ≤ 5798309) (hY : p.cycles + Y₀ + Y₁ ≤ 785376754) :
    TreeCost (p.add (c₀.add c₁)) := by
  obtain ⟨p1, p2⟩ := hp
  obtain ⟨a₀, b₀, d₀⟩ := h₀
  obtain ⟨a₁, b₁, d₁⟩ := h₁
  unfold TreeCost
  simp only [ExecCost.add]
  omega

theorem treeCost_three {p c₀ c₁ c₂ : ExecCost} {B₀ B₁ B₂ Y₀ Y₁ Y₂ : Nat} (hp : p.blocks = 0 ∧ p.calls = 0)
    (h₀ : LayerCost B₀ Y₀ c₀) (h₁ : LayerCost B₁ Y₁ c₁) (h₂ : LayerCost B₂ Y₂ c₂)
    (hB : B₀ + B₁ + B₂ ≤ 5798309) (hY : p.cycles + Y₀ + Y₁ + Y₂ ≤ 785376754) :
    TreeCost (p.add (c₀.add (c₁.add c₂))) := by
  obtain ⟨p1, p2⟩ := hp
  obtain ⟨a₀, b₀, d₀⟩ := h₀
  obtain ⟨a₁, b₁, d₁⟩ := h₁
  obtain ⟨a₂, b₂, d₂⟩ := h₂
  unfold TreeCost
  simp only [ExecCost.add]
  omega

/-- `MsUPost`'s `Cost cst K b` is a `LayerCost`. -/
theorem layerCost_of_search {c : ExecCost} {K b : Nat} (h : c.cycles ≤ 130 * c.blocks + K ∧ c.blocks = b ∧ c.calls = b) :
    LayerCost b K c := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, by omega, h1⟩

/-- A run that adds cycles and no blocks or calls raises `Y` by its cycles. -/
theorem layerCost_add {B Y E : Nat} {c d : ExecCost} (h : LayerCost B Y c) (hd : d.blocks = 0 ∧ d.calls = 0)
    (hc : d.cycles ≤ E) : LayerCost B (Y + E) (c.add d) := by
  obtain ⟨a, b, e⟩ := h
  obtain ⟨d1, d2⟩ := hd
  unfold LayerCost
  simp only [ExecCost.add]
  omega

theorem layerCost_add' {B Y E : Nat} {c d : ExecCost} (h : LayerCost B Y c) (hd : d.blocks = 0 ∧ d.calls = 0)
    (hc : d.cycles ≤ E) : LayerCost B (Y + E) (d.add c) := by
  obtain ⟨a, b, e⟩ := h
  obtain ⟨d1, d2⟩ := hd
  unfold LayerCost
  simp only [ExecCost.add]
  omega

/-- Blocks of the search of layer `l`. -/
def Bl (l : Nat) : Nat := mTop l + (htShape l).hard
/-- Cycle constant of the search of layer `l`. -/
def Yl (l : Nat) : Nat := msCyc l + PC * mTop l

theorem yl_sum : Yl 0 + Yl 1 + Yl 2 = 598518696 := by
  unfold Yl
  decide +kernel

theorem mtop_sum : mTop 0 + mTop 1 + mTop 2 = 3290938 := by
  decide +kernel

theorem blocks_sum : Bl 0 + Bl 1 + Bl 2 ≤ 5798309 := by
  unfold Bl
  decide +kernel

theorem yl_margin : Yl 0 + Yl 1 + Yl 2 + 186858058 = 785376754 := by
  rw [yl_sum]

#print axioms treeCost_one
#print axioms treeCost_two
#print axioms treeCost_three
#print axioms layerCost_of_search
#print axioms layerCost_add
#print axioms yl_sum
#print axioms mtop_sum
#print axioms blocks_sum

end Alias29.Images.FieldTree.Sr
