import Uniform2754HighSourceOrderedEventComb
/-!
No chain inside a block (rabatelr-1, CH47; ruling 1008Z).  No `sorry`.  Additive.

Setting: the target path is at `x0` at date `a0` (for block `m`, `a0 = 4m`), and every node of every cover of the block
descends from `x0` (all roots of the block are at dates `a0 + 1 .. a0 + 4`).  A helper that holds the leaf cell
`vis t1 w` (`w` an outside parent of an open node `z` at `t1`) never holds a later leaf cell `vis t2 v` (`v` an outside
parent of an open node `z2` at `t2 > t1`) while `t2 <= a0 + 9`.

* `zr x` : the residue of the site `x` in `ZMod 2049`.  (Own name: `Geo` has `zc`, and is not imported here.)
* `DescZ o n x` : `x = 2^n o + e` with `e < 2^n`, the descendants of `o` at depth `n` (`descZ_step`, `descZ_pos`).
* `other_parent` : two different parents of one kid differ by `1024` or `1025`.
* `no_chain` : the interval argument.  With `n = n1 + g <= 9`, the difference of the two sides, less `2049 * 2^(g-1)`,
  lies strictly between `-2049` and `0`.  At `n = 10` it can vanish (a measured chain: worst path, start 1000).
* `no_chain_tapes` : the same fact for a helper's positions on the tapes.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

/-- The residue of a site. -/
def zr (x : Site) : ZMod 2049 := (x.val : ZMod 2049)

theorem zr_step (x : Site) (b : Bool) : zr (step x b) = 2 * zr x + (b.toNat : ZMod 2049) := by
  show ((((2 * x.val + b.toNat) % 2049 : ℕ)) : ZMod 2049) = 2 * (x.val : ZMod 2049) + (b.toNat : ZMod 2049)
  rw [ZMod.natCast_mod]
  push_cast
  ring

/-- `x` is a descendant of `o` at depth `n`, as residues. -/
def DescZ (o : Site) (n : ℕ) (x : Site) : Prop :=
  ∃ e : ℕ, e < 2 ^ n ∧ zr x = 2 ^ n * zr o + (e : ZMod 2049)

theorem descZ_zero (o : Site) : DescZ o 0 o := ⟨0, by norm_num, by simp⟩

theorem descZ_step {o x : Site} {n : ℕ} (h : DescZ o n x) (b : Bool) : DescZ o (n + 1) (step x b) := by
  obtain ⟨e, he, hx⟩ := h
  refine ⟨2 * e + b.toNat, ?_, ?_⟩
  · have hb : b.toNat ≤ 1 := Bool.toNat_le b
    rw [pow_succ]
    omega
  · rw [zr_step, hx, pow_succ]
    push_cast
    ring

theorem descZ_pos {H : Type} (p : Tapes H) (h : H) (t : ℕ) :
    ∀ g, DescZ (p.pos h t) g (p.pos h (t + g)) := by
  intro g
  induction g with
  | zero => exact descZ_zero _
  | succ g ih =>
    rw [← Nat.add_assoc, p.follows h (t + g)]
    exact descZ_step ih _

set_option maxHeartbeats 4000000 in
theorem other_parent_nat (W Z bn bn' : ℕ) (hW : W < 2049) (hZ : Z < 2049) (hb : bn ≤ 1) (hb' : bn' ≤ 1)
    (hv : (2 * W + bn) % 2049 = (2 * Z + bn') % 2049) (hne : W ≠ Z) :
    W = (Z + 1024) % 2049 ∨ W = (Z + 1025) % 2049 := by
  rcases (show bn = 0 ∨ bn = 1 by omega) with rfl | rfl <;>
    rcases (show bn' = 0 ∨ bn' = 1 by omega) with rfl | rfl <;>
    omega

/-- Two different parents of one kid differ by `1024` or `1025`. -/
theorem other_parent {w z : Site} {b b' : Bool} (h : step w b = step z b') (hne : w ≠ z) :
    ∃ ε : ℕ, ε ≤ 1 ∧ zr w = zr z + 1024 + (ε : ZMod 2049) := by
  have hv : (2 * w.val + b.toNat) % 2049 = (2 * z.val + b'.toNat) % 2049 := Fin.val_eq_of_eq h
  have hne' : w.val ≠ z.val := fun e => hne (Fin.ext e)
  have key := other_parent_nat w.val z.val b.toNat b'.toNat w.isLt z.isLt (Bool.toNat_le b) (Bool.toNat_le b')
    hv hne'
  rcases key with e | e
  · refine ⟨0, by norm_num, ?_⟩
    show (w.val : ZMod 2049) = (z.val : ZMod 2049) + 1024 + ((0 : ℕ) : ZMod 2049)
    rw [e, ZMod.natCast_mod]
    push_cast
    ring
  · refine ⟨1, le_rfl, ?_⟩
    show (w.val : ZMod 2049) = (z.val : ZMod 2049) + 1024 + ((1 : ℕ) : ZMod 2049)
    rw [e, ZMod.natCast_mod]
    push_cast
    ring

/-- The interval argument: a descendant (depth `g >= 1`) of an outside parent of `z` (depth `n1` under `x0`) is not an
outside parent of `z2` (depth `n1 + g` under `x0`) when `n1 + g <= 9`. -/
theorem no_chain {x0 z z2 w u : Site} {n1 g : ℕ} (hg : 1 ≤ g) (hn : n1 + g ≤ 9)
    (hz : DescZ x0 n1 z) (hz2 : DescZ x0 (n1 + g) z2)
    {ε : ℕ} (hε : ε ≤ 1) (hw : zr w = zr z + 1024 + (ε : ZMod 2049))
    (hu : DescZ w g u) {ε2 : ℕ} (hε2 : ε2 ≤ 1) :
    zr u ≠ zr z2 + 1024 + (ε2 : ZMod 2049) := by
  intro heq
  obtain ⟨o1, ho1, hz⟩ := hz
  obtain ⟨o2, ho2, hz2⟩ := hz2
  obtain ⟨e, he, hu⟩ := hu
  set P : ℕ := 2 ^ g with hP
  set N : ℕ := 2 ^ (n1 + g) with hN
  obtain ⟨G, hG⟩ : ∃ G : ℕ, P = 2 * G ∧ 1 ≤ G ∧ G ≤ 256 := by
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    refine ⟨2 ^ g', by rw [hP, pow_succ]; ring, Nat.one_le_two_pow, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) (show g' ≤ 8 by omega)).trans (by norm_num)
  have hN512 : N ≤ 512 :=
    (Nat.pow_le_pow_right (by norm_num) hn).trans (by norm_num)
  have hPN : P * 2 ^ n1 = N := by rw [hP, hN, pow_add, mul_comm]
  have hA : P * o1 + e < N := by
    have h1 : P * o1 + e < P * (o1 + 1) := by rw [mul_add, mul_one]; omega
    have h2 : P * (o1 + 1) ≤ P * 2 ^ n1 := Nat.mul_le_mul_left _ ho1
    omega
  -- the equation of residues, with the `x0` terms cancelled
  have hcast : (((P * o1 + e) + P * 1024 + P * ε : ℕ) : ZMod 2049) = ((o2 + 1024 + ε2 : ℕ) : ZMod 2049) := by
    have hPz : (P : ZMod 2049) * (2 : ZMod 2049) ^ n1 = (N : ZMod 2049) := by
      have := congrArg (Nat.cast : ℕ → ZMod 2049) hPN
      push_cast at this
      exact this
    have hPc : (P : ZMod 2049) = (2 : ZMod 2049) ^ g := by rw [hP]; push_cast; ring
    have hNc : (N : ZMod 2049) = (2 : ZMod 2049) ^ (n1 + g) := by rw [hN]; push_cast; ring
    rw [hu, hw, hz] at heq
    rw [hz2] at heq
    push_cast
    rw [hPc]
    rw [hPc, hNc] at hPz
    linear_combination heq + (zr x0) * hPz
  have hmod : ((P * o1 + e) + P * 1024 + P * ε) % 2049 = (o2 + 1024 + ε2) % 2049 :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  generalize P * o1 + e = A at hA hmod
  have hB : P * ε ≤ P := by
    calc P * ε ≤ P * 1 := Nat.mul_le_mul_left _ hε
      _ = P := mul_one P
  generalize P * ε = B at hB hmod
  have ho2' : o2 < N := ho2
  obtain ⟨hPG, hG1, hG256⟩ := hG
  clear_value P N
  clear hPN hu hw hz hz2 heq hcast ho1 he ho2 hP hN
  subst hPG
  have hred : A + 2 * G * 1024 + B = (A + (2049 - G) + B) + 2049 * (G - 1) := by omega
  rw [hred, Nat.add_mul_mod_self_left] at hmod
  omega

/-- On the tapes: a helper at an outside parent `w` of `z` at `t1` is not at an outside parent `v` of `z2` at
`t2 = t1 + g`, when both nodes descend from `x0` at their depths below the date `a0` and `t2 <= a0 + 9`. -/
theorem no_chain_tapes {H : Type} (p : Tapes H) (h : H) {x0 : Site} {a0 t1 g : ℕ}
    (hg : 1 ≤ g) (ha : a0 ≤ t1) (hT : t1 + g ≤ a0 + 9)
    {z z2 w v : Site} (hz : DescZ x0 (t1 - a0) z) (hz2 : DescZ x0 (t1 + g - a0) z2)
    {b b' : Bool} (hwz : step w b = step z b') (hwne : w ≠ z)
    {c c' : Bool} (hvz : step v c = step z2 c') (hvne : v ≠ z2)
    (h1 : p.pos h t1 = w) : p.pos h (t1 + g) ≠ v := by
  intro h2
  obtain ⟨ε, hε, hw⟩ := other_parent hwz hwne
  obtain ⟨ε2, hε2, hv⟩ := other_parent hvz hvne
  have hu : DescZ w g v := by rw [← h1, ← h2]; exact descZ_pos p h t1 g
  have e : t1 + g - a0 = (t1 - a0) + g := by omega
  rw [e] at hz2
  exact no_chain hg (by omega) hz hz2 hε hw hu hε2 hv

#print axioms other_parent
#print axioms no_chain
#print axioms no_chain_tapes
end Short2755.Primary.RootGame.Alias29.Contacts
