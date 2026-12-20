import Uniform2754IncompleteCollapse
import Uniform2754IncompleteSeedStep
/-!
The collapsed last block of the Incomplete suffix on a two-window vector (judeallred-f1, CH40b).

The vector stored after the cut-32 block has no name in the two oldest windows (`two tv`: a value
`tv k a u` at the states `(k, a, u, 0, 0)`).  On such a vector the collapsed last block
(`IncompleteCollapse.collapsedGroup`) splits by the number `x` of names of the latest word of the
stored vector: these names pass through the block untouched and only shift the second entry degree.
For each `x` what remains is one block on a seed (`IncompleteBlockFold.seed`), namely on the slice
`vx x` of the vector, for the block `sumBlock B`: the capacity, return fee and groups of `B`, the
two oldest windows merged, and as word table the table of `B` summed over the incoming centers with
the entry divisor `1/k!`.

`collapsedGroup_two_le` is that statement for one penalty group, with a common scale `σ` of the
slices, and `collapsed_two_le` for the block.  Nothing here is data: the per-`x` seed steps are
then bounded exactly like the cut-32 step (`IncompleteSeedStep.groupValue_seed`).
-/
namespace Uniform2754.IncompleteCollapseTop

open Finset BlockFold IncompleteBlockFold IncompleteCollapse IncompleteSeedStep

/-- A vector with no name in the two oldest windows. -/
def two (tv : ℕ → ℕ → ℕ → ℚ≥0) : Vec Cut ℚ≥0 := fun s => if s.c = 0 ∧ s.d = 0 then tv s.k s.a s.u else 0

/-- The block read through the entry: the word table summed over the incoming centers with the
divisor `1/k!`, held at zero centers, and the two oldest windows merged. -/
def sumBlock (B : Block) : Block :=
  ⟨B.cap, B.ret, true, fun good m k n i =>
    if k = 0 then ∑ k' ∈ range (n + 1), B.word good m k' (n - k') i * (k'.factorial : ℚ≥0)⁻¹ else 0, B.groups⟩

theorem sumBlock_word (B : Block) (good : Bool) (m a i : ℕ) :
    (sumBlock B).word good m 0 (a - 0) i
      = ∑ k ∈ range (a + 1), B.word good m k (a - k) i * (k.factorial : ℚ≥0)⁻¹ := rfl

/-- **The reuse step on a two-window vector keeps one term.** -/
theorem contract_two (B : Block) (g : Group) (tv : ℕ → ℕ → ℕ → ℚ≥0) (i L x y z : ℕ) :
    contract B g (two tv) i L x y z
      = if z = 0 ∧ g.lo ≤ y + L ∧ y + L ≤ g.hi ∧ i + x + y + L ≤ B.cap then
          tv i x (y + L) * ((L.factorial * (y + L).choose L : ℕ) : ℚ≥0) else 0 := by
  unfold contract two
  by_cases hz : z = 0
  · subst hz
    by_cases hc : g.lo ≤ y + L ∧ y + L ≤ g.hi ∧ i + x + y + L ≤ B.cap
    · rw [if_pos (by simpa using hc), if_pos ⟨rfl, hc⟩, sum_eq_single L]
      · simp [phi_zero]
      · intro j hj hne
        rw [mem_range] at hj
        refine sum_eq_zero fun c _ => ?_
        rw [if_neg (by dsimp only; omega), zero_mul]
      · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self L)) h
    · rw [if_neg (by simpa using hc), if_neg (fun h => hc h.2)]
  · have hr : ¬ (z = 0 ∧ g.lo ≤ y + L ∧ y + L ≤ g.hi ∧ i + x + y + L ≤ B.cap) := fun h => hz h.1
    rw [if_neg hr]
    split_ifs
    · refine sum_eq_zero fun j hj => sum_eq_zero fun c _ => ?_
      rw [mem_range] at hj
      rw [if_neg (by dsimp only; omega), zero_mul]
    · rfl

theorem returns_two_zero (B : Block) (g : Group) (tv : ℕ → ℕ → ℕ → ℚ≥0) (a l i x y z : ℕ) (h : z ≠ 0) :
    returns B g (two tv) a l i x y z = 0 := by
  unfold returns
  refine sum_eq_zero fun r _ => ?_
  rw [contract_two, if_neg (fun hc => h hc.1), zero_mul]

section Group

variable (B : Block) (g : Group) (hcap : B.cap = 29) (w : ℕ → ℕ → ℚ≥0) (tv : ℕ → ℕ → ℕ → ℚ≥0) (σ : ℚ≥0)
  (vx : ℕ → ℕ → ℕ → ℚ≥0) (htv : ∀ x i h, i + x + h ≤ 29 → tv i x h = σ * vx x i h)

include hcap htv in
/-- The returns on the two-window vector are those of the slice `x` on the seed, up to the scale. -/
theorem returns_two_le (a l i x y : ℕ) :
    returns B g (two tv) a l i x y 0 ≤ σ * returns (sumBlock B) g (seed (vx x)) a l i 0 y 0 := by
  unfold returns
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [contract_two, contract_seed]
  have hcap' : (sumBlock B).cap = B.cap := rfl
  have hret' : (sumBlock B).ret = B.ret := rfl
  rw [hcap', hret']
  by_cases hc : g.lo ≤ y + (l + r) ∧ y + (l + r) ≤ g.hi ∧ i + x + y + (l + r) ≤ B.cap
  · rw [if_pos ⟨rfl, hc⟩, if_pos ⟨rfl, rfl, hc.1, hc.2.1, by omega⟩, htv x i _ (by rw [hcap] at hc; omega)]
    exact le_of_eq (by ring)
  · rw [if_neg (fun h => hc h.2), zero_mul]
    exact zero_le

/-- The entry weight of the slice `x` at the state `(0, I, U)`, with the scale. -/
def cw (t : ℕ × ℕ × ℕ) : ℚ≥0 := if t.2.1 + t.2.2 + t.1 ≤ 29 then w t.2.1 (t.2.2 + t.1) * σ else 0

/-- The summand of the collapsed block at one monomial, with the oldest window empty. -/
def fxy (good : Bool) (m a : ℕ) (v : Mon) (x y : ℕ) : ℚ≥0 :=
  if v.j + a ≤ 29 ∧ v.l ≤ min g.hi (29 - a) ∧ x + y + v.j + a ≤ 29 then
    w (a + v.e) (v.j - v.e + x + y) * σ
      * ((∑ i ∈ range (a + 1), (sumBlock B).word good m 0 (a - 0) i
          * returns (sumBlock B) g (seed (vx x)) a v.l i 0 y 0) * v.w)
  else 0

include hcap htv in
theorem v_le1 (good : Bool) (m a : ℕ) (v : Mon) :
    ∑ x ∈ range 30, ∑ y ∈ range 30, ∑ z ∈ range 30, ∑ k ∈ range (a + 1),
        (if v.j + a ≤ 29 ∧ v.l ≤ min g.hi (29 - a) ∧ k ≤ a ∧ x + y + z + v.j + a ≤ 29 then
          w (a + v.e) (v.j - v.e + x + y + z) * (k.factorial : ℚ≥0)⁻¹
            * ((∑ i ∈ range (a + 1), B.word good m k (a - k) i * returns B g (two tv) a v.l i x y z) * v.w)
        else 0)
      ≤ ∑ x ∈ range 30, ∑ y ∈ range 30, fxy B g w σ vx good m a v x y := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [sum_eq_single 0]
  · unfold fxy
    by_cases hc : v.j + a ≤ 29 ∧ v.l ≤ min g.hi (29 - a) ∧ x + y + v.j + a ≤ 29
    · rw [if_pos hc]
      calc ∑ k ∈ range (a + 1),
            (if v.j + a ≤ 29 ∧ v.l ≤ min g.hi (29 - a) ∧ k ≤ a ∧ x + y + 0 + v.j + a ≤ 29 then
              w (a + v.e) (v.j - v.e + x + y + 0) * (k.factorial : ℚ≥0)⁻¹
                * ((∑ i ∈ range (a + 1), B.word good m k (a - k) i * returns B g (two tv) a v.l i x y 0) * v.w)
            else 0)
          ≤ ∑ k ∈ range (a + 1), w (a + v.e) (v.j - v.e + x + y) * (k.factorial : ℚ≥0)⁻¹
              * ((∑ i ∈ range (a + 1), B.word good m k (a - k) i
                  * (σ * returns (sumBlock B) g (seed (vx x)) a v.l i 0 y 0)) * v.w) := by
            refine sum_le_sum fun k hk => ?_
            rw [mem_range] at hk
            rw [if_pos ⟨hc.1, hc.2.1, by omega, by omega⟩, add_zero]
            exact mul_le_mul' le_rfl (mul_le_mul' (sum_le_sum fun i _ =>
              mul_le_mul' le_rfl (returns_two_le B g hcap tv σ vx htv a v.l i x y)) le_rfl)
        _ = _ := by
            simp only [sumBlock_word, sum_mul, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
            ring
    · rw [if_neg hc]
      refine le_of_eq (sum_eq_zero fun k _ => ?_)
      rw [if_neg (fun h => hc ⟨h.1, h.2.1, by omega⟩)]
  · intro z _ hz
    refine sum_eq_zero fun k _ => ?_
    split_ifs
    · rw [sum_eq_zero fun i _ => by rw [returns_two_zero B g tv a v.l i x y z hz, mul_zero], zero_mul, mul_zero]
    · rfl
  · intro h; exact absurd (mem_range.mpr (by norm_num)) h

/-- The summand of one penalty group of the block `sumBlock B` on the seed `vx t.1` at the state
`(0, t.2.1, t.2.2)`, at one monomial. -/
def gsum (good : Bool) (m a : ℕ) (v : Mon) (t : ℕ × ℕ × ℕ) : ℚ≥0 :=
  ∑ x ∈ range 30, ∑ y ∈ range 30, ∑ z ∈ range 30,
    if v.j + a ≤ 29 ∧ v.l ≤ min g.hi (29 - a) ∧ 0 ≤ a ∧ x + y + z + v.j + a ≤ 29
        ∧ target (sumBlock B) 0 a v x y z = ⟨0, t.2.1, t.2.2, 0, 0⟩ then
      (∑ i ∈ range (a + 1), (sumBlock B).word good m 0 (a - 0) i
        * returns (sumBlock B) g (seed (vx t.1)) a v.l i x y z) * v.w
    else 0

theorem v_le2 (good : Bool) (m a : ℕ) (v : Mon) (hv : v.e ≤ v.j) :
    ∑ x ∈ range 30, ∑ y ∈ range 30, fxy B g w σ vx good m a v x y
      ≤ ∑ t ∈ range 30 ×ˢ range 30 ×ˢ range 30, cw w σ t * gsum B g vx good m a v t := by
  rw [sum_product]
  refine sum_le_sum fun x hx => ?_
  rw [sum_product]
  -- the term of `gsum` with nothing in the latest and the oldest window
  set gt : ℕ → ℕ → ℕ → ℚ≥0 := fun I U y =>
    if v.j + a ≤ 29 ∧ v.l ≤ min g.hi (29 - a) ∧ 0 ≤ a ∧ 0 + y + 0 + v.j + a ≤ 29
        ∧ target (sumBlock B) 0 a v 0 y 0 = ⟨0, I, U, 0, 0⟩ then
      (∑ i ∈ range (a + 1), (sumBlock B).word good m 0 (a - 0) i
        * returns (sumBlock B) g (seed (vx x)) a v.l i 0 y 0) * v.w
    else 0 with hgt
  have h1 : ∀ y ∈ range 30, fxy B g w σ vx good m a v x y
      ≤ ∑ I ∈ range 30, ∑ U ∈ range 30, cw w σ (x, I, U) * gt I U y := by
    intro y _
    unfold fxy
    split_ifs with hc
    · have hI : a + v.e ∈ range 30 := mem_range.mpr (by omega)
      have hU : v.j - v.e + y ∈ range 30 := mem_range.mpr (by omega)
      refine le_trans (le_of_eq ?_) ((single_le_sum (f := fun U => cw w σ (x, a + v.e, U) * gt (a + v.e) U y)
        (fun _ _ => zero_le) hU).trans (single_le_sum (f := fun I => ∑ U ∈ range 30, cw w σ (x, I, U) * gt I U y)
        (fun _ _ => zero_le) hI))
      have ht : target (sumBlock B) 0 a v 0 y 0 = ⟨0, a + v.e, v.j - v.e + y, 0, 0⟩ := by
        simp [target, sumBlock]
      rw [hgt]
      dsimp only [cw]
      rw [if_pos (by omega), if_pos ⟨hc.1, hc.2.1, Nat.zero_le a, by omega, ht⟩,
        show v.j - v.e + y + x = v.j - v.e + x + y by omega]
    · exact zero_le
  have h2 : ∀ I ∈ range 30, ∀ U ∈ range 30, ∑ y ∈ range 30, gt I U y ≤ gsum B g vx good m a v (x, I, U) := by
    intro I _ U _
    unfold gsum
    refine le_trans (sum_le_sum fun y hy => ?_) (single_le_sum
      (f := fun x' => ∑ y ∈ range 30, ∑ z ∈ range 30,
        if v.j + a ≤ 29 ∧ v.l ≤ min g.hi (29 - a) ∧ 0 ≤ a ∧ x' + y + z + v.j + a ≤ 29
            ∧ target (sumBlock B) 0 a v x' y z = ⟨0, I, U, 0, 0⟩ then
          (∑ i ∈ range (a + 1), (sumBlock B).word good m 0 (a - 0) i
            * returns (sumBlock B) g (seed (vx x)) a v.l i x' y z) * v.w
        else 0)
      (fun _ _ => zero_le) (mem_range.mpr (by norm_num : 0 < 30)))
    exact single_le_sum
      (f := fun z => if v.j + a ≤ 29 ∧ v.l ≤ min g.hi (29 - a) ∧ 0 ≤ a ∧ 0 + y + z + v.j + a ≤ 29
            ∧ target (sumBlock B) 0 a v 0 y z = ⟨0, I, U, 0, 0⟩ then
          (∑ i ∈ range (a + 1), (sumBlock B).word good m 0 (a - 0) i
            * returns (sumBlock B) g (seed (vx x)) a v.l i 0 y z) * v.w
        else 0)
      (fun _ _ => zero_le) (mem_range.mpr (by norm_num : 0 < 30))
  calc ∑ y ∈ range 30, fxy B g w σ vx good m a v x y
      ≤ ∑ y ∈ range 30, ∑ I ∈ range 30, ∑ U ∈ range 30, cw w σ (x, I, U) * gt I U y := sum_le_sum h1
    _ = ∑ I ∈ range 30, ∑ U ∈ range 30, cw w σ (x, I, U) * ∑ y ∈ range 30, gt I U y := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun I _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun U _ => ?_
        rw [mul_sum]
    _ ≤ ∑ I ∈ range 30, ∑ U ∈ range 30, cw w σ (x, I, U) * gsum B g vx good m a v (x, I, U) :=
        sum_le_sum fun I hI => sum_le_sum fun U hU => mul_le_mul' le_rfl (h2 I hI U hU)

/-- A weighted sum over an index commutes with the sums of a penalty group. -/
theorem comm_aux {ι : Type} (S : Finset ι) (c : ι → ℚ≥0) (A M : Finset ℕ) (mons : Bool → ℕ → ℕ → List Mon)
    (G : ι → ℕ → Bool → ℕ → Mon → ℚ≥0) :
    ∑ t ∈ S, c t * ∑ a ∈ A, ∑ good : Bool, ∑ m ∈ M, ((mons good m a).map fun v => G t a good m v).sum
      = ∑ a ∈ A, ∑ good : Bool, ∑ m ∈ M, ((mons good m a).map fun v => ∑ t ∈ S, c t * G t a good m v).sum := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun good _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [← List.sum_map_mul_left]
  rw [sum_list_comm]

include hcap htv in
/-- **One penalty group of the collapsed block on a two-window vector** is a weighted sum of seed
steps of `sumBlock B`, one per number `t.1` of names of the latest word of the vector and target
state `(0, t.2.1, t.2.2)`. -/
theorem collapsedGroup_two_le (hmon : ∀ good m a, ∀ v ∈ g.mons good m a, v.e ≤ v.j) :
    collapsedGroup B g w (two tv)
      ≤ ∑ t ∈ range 30 ×ˢ range 30 ×ˢ range 30,
          cw w σ t * groupValue (sumBlock B) g (seed (vx t.1)) ⟨0, t.2.1, t.2.2, 0, 0⟩ := by
  have e : ∀ t : ℕ × ℕ × ℕ, groupValue (sumBlock B) g (seed (vx t.1)) ⟨0, t.2.1, t.2.2, 0, 0⟩
      = ∑ a ∈ range 30, ∑ good : Bool, ∑ m ∈ range 16,
          ((g.mons good m a).map fun v => gsum B g vx good m a v t).sum := by
    intro t
    unfold groupValue gsum
    have hcap' : (sumBlock B).cap = 29 := hcap
    rw [hcap']
  rw [sum_congr rfl fun t _ => by rw [e t], comm_aux]
  unfold collapsedGroup
  rw [hcap]
  refine sum_le_sum fun a _ => sum_le_sum fun good _ => sum_le_sum fun m _ => List.sum_le_sum fun v hv => ?_
  exact (v_le1 B g hcap w tv σ vx htv good m a v).trans (v_le2 B g w σ vx good m a v (hmon good m a v hv))

end Group

/-- **The collapsed block on a two-window vector**, as seed steps of `sumBlock B`. -/
theorem collapsed_two_le (B : Block) (hcap : B.cap = 29) (w : ℕ → ℕ → ℚ≥0) (tv : ℕ → ℕ → ℕ → ℚ≥0) (σ : ℚ≥0)
    (vx : ℕ → ℕ → ℕ → ℚ≥0) (htv : ∀ x i h, i + x + h ≤ 29 → tv i x h = σ * vx x i h)
    (hmon : ∀ g ∈ B.groups, ∀ good m a, ∀ v ∈ g.mons good m a, v.e ≤ v.j) :
    collapsed B w (two tv)
      ≤ (B.groups.map fun g => ∑ t ∈ range 30 ×ˢ range 30 ×ˢ range 30,
          cw w σ t * groupValue (sumBlock B) g (seed (vx t.1)) ⟨0, t.2.1, t.2.2, 0, 0⟩).sum := by
  unfold collapsed
  exact List.sum_le_sum fun g hg => collapsedGroup_two_le B g hcap w tv σ vx htv (hmon g hg)

#print axioms contract_two
#print axioms collapsedGroup_two_le
#print axioms collapsed_two_le

end Uniform2754.IncompleteCollapseTop
