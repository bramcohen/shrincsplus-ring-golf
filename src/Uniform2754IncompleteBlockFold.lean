import Uniform2754BlockFoldGeneric
import Uniform2754IncompleteWord
/-!
The Incomplete (gap) suffix as a block fold (judeallred-f1, CH40b).

The incomplete interior charge prices its last words by a backward fold over four-slot rank words:
the suffix replay behind `wave(b)` in `pack_join_incomp.py` (cuts 32 and 28), whose C++ is emitted
by `multi_deep_wide.py cpp`.  This file states that fold once over `Uniform2754.BlockFold`, with
the word table, the slot polynomials and the return fee as block parameters.  Nothing here is data.

* `Cut` is the state at a cut: `k` centers entering the next word, `a` names first used in the
  most recent word, and `u, c, d` names first used in the three windows before it.  Only the value
  vector `Vec Cut ℚ≥0` passes between blocks.
* A block does three things to the next-date vector, in this order:
  1. `contract`: `L` of the older names are reused in this word, ordered (`L !`), chosen among the
     `u` names (`C(u, j)`) and among the `c + d` names with the fourth window discounted by a third
     (`phi`, bounded by the Vandermonde coefficient in `phi_le`);
  2. `returns`: `r` of the `a - i` ordinary names that left this word come back later and pay the
     return fee `ret` each (`1/256` from cut 32, `1/512` from cut 28);
  3. the word itself: `word good m k n i` is the weight that `k` centers and `n` fresh names leave
     `i` survivors with failure mask `m` (`IncompleteWord.table`, a closed form in the word law),
     times a monomial `(j, l, e, w)` of the slot polynomial of that mask: `j` secondary names, `l`
     of them reused, `e` in the early class.
* `kernel` is their composition, `kernel_mono` the one proof the generic library needs, and
  `rowBound` closes the chain: a block-by-block valid list of stored vectors dominates the exact
  fold under the entry weights (`waveWt`: the divisor `k !` and a weight in the two degrees that
  `wave` keeps).

The extra state relative to `BLOCK_STATE.md` is inside the block only: the four-bit failure mask
and the good flag are summed out before the vector is stored.  What crosses a block boundary is
`(k, a, u, c, d)`: the live count and four age buckets of named labels.

No statement here links the exact fold to the archived binary64 outputs.
-/
namespace Uniform2754.IncompleteBlockFold

open Finset BlockFold

/-- The state at a cut. -/
structure Cut where
  k : ℕ
  a : ℕ
  u : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq, Repr

/-- A monomial of a slot polynomial: `j` secondary names, `l` reused, `e` early, weight `w`. -/
structure Mon where
  j : ℕ
  l : ℕ
  e : ℕ
  w : ℚ≥0

/-- A penalty group: the range of older-name counts it serves and its slot polynomials, by good
flag, failure mask and number of names in the word. -/
structure Group where
  lo : ℕ
  hi : ℕ
  mons : Bool → ℕ → ℕ → List Mon

/-- The parameters of a block. -/
structure Block where
  cap : ℕ
  ret : ℚ≥0
  merge : Bool
  word : Bool → ℕ → ℕ → ℕ → ℕ → ℚ≥0
  groups : List Group

/-- The block of a rank-word law: its word table is the closed form of `IncompleteWord`. -/
def Block.ofWords {ι : Type} (words : Finset ι) (p : ι → ℕ → ℚ≥0) (fee : ι → ℚ≥0)
    (cap : ℕ) (ret : ℚ≥0) (merge : Bool) (groups : List Group) : Block :=
  ⟨cap, ret, merge, IncompleteWord.table words p fee, groups⟩

/-- Reuse coefficient of `l` names among `c` third-window and `d` fourth-window names, the latter
at a third each. -/
def phi (c d l : ℕ) : ℚ≥0 := ∑ s ∈ range (l + 1), (d.choose s * c.choose (l - s) : ℕ) * 3⁻¹ ^ s

/-- **Closed form.**  The reuse coefficient is at most the Vandermonde count `C(c + d, l)`. -/
theorem phi_le (c d l : ℕ) : phi c d l ≤ ((d + c).choose l : ℕ) := by
  unfold phi
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  refine sum_le_sum fun s _ => ?_
  have h : (3⁻¹ : ℚ≥0) ^ s ≤ 1 := pow_le_one₀ zero_le (by
    rw [← NNRat.coe_le_coe]; push_cast; norm_num)
  calc ((d.choose s * c.choose (l - s) : ℕ) : ℚ≥0) * 3⁻¹ ^ s
      ≤ ((d.choose s * c.choose (l - s) : ℕ) : ℚ≥0) * 1 := mul_le_mul' le_rfl h
    _ = _ := mul_one _

variable (B : Block) (g : Group)

/-- Step 1: `L` older names are reused in this word. -/
def contract (T : Vec Cut ℚ≥0) (i L x y z : ℕ) : ℚ≥0 :=
  if g.lo ≤ y + z + L ∧ y + z + L ≤ g.hi ∧ i + x + y + z + L ≤ B.cap then
    ∑ j ∈ range (L + 1), ∑ c ∈ range (z + L - j + 1),
      T ⟨i, x, y + j, c, z + L - j - c⟩ * ((L.factorial * (y + j).choose j : ℕ) * phi c (z + L - j - c) (L - j))
  else 0

/-- Step 2: `r` of the `a - i` departed names of this word return later, at `ret` each. -/
def returns (T : Vec Cut ℚ≥0) (a l i x y z : ℕ) : ℚ≥0 :=
  ∑ r ∈ range (min (a - i) (g.hi - l) + 1), contract B g T i (l + r) x y z * (((a - i).choose r : ℕ) * B.ret ^ r)

/-- The state a monomial writes to. -/
def target (k a : ℕ) (v : Mon) (x y z : ℕ) : Cut :=
  ⟨k, a - k + v.e, v.j - v.e + x + (if B.merge then y else 0), if B.merge then 0 else y, z⟩

/-- One penalty group of the block, as the value of state `s`. -/
def groupValue (T : Vec Cut ℚ≥0) (s : Cut) : ℚ≥0 :=
  ∑ a ∈ range (B.cap + 1), ∑ good : Bool, ∑ m ∈ range 16,
    ((g.mons good m a).map fun v =>
      ∑ x ∈ range (B.cap + 1), ∑ y ∈ range (B.cap + 1), ∑ z ∈ range (B.cap + 1),
        if v.j + a ≤ B.cap ∧ v.l ≤ min g.hi (B.cap - a) ∧ s.k ≤ a ∧ x + y + z + v.j + a ≤ B.cap
            ∧ target B s.k a v x y z = s then
          (∑ i ∈ range (a + 1), B.word good m s.k (a - s.k) i * returns B g T a v.l i x y z) * v.w
        else 0).sum

/-- One block of the fold: the sum of its penalty groups. -/
def kernel : Kernel Cut ℚ≥0 := fun T s => (B.groups.map fun g => groupValue B g T s).sum

theorem contract_mono {T T' : Vec Cut ℚ≥0} (h : Vle T T') (i L x y z : ℕ) :
    contract B g T i L x y z ≤ contract B g T' i L x y z := by
  unfold contract
  split_ifs
  · exact sum_le_sum fun j _ => sum_le_sum fun c _ => mul_le_mul' (h _) le_rfl
  · exact le_rfl

theorem returns_mono {T T' : Vec Cut ℚ≥0} (h : Vle T T') (a l i x y z : ℕ) :
    returns B g T a l i x y z ≤ returns B g T' a l i x y z := by
  unfold returns
  exact sum_le_sum fun r _ => mul_le_mul' (contract_mono B g h _ _ _ _ _) le_rfl

theorem groupValue_mono {T T' : Vec Cut ℚ≥0} (h : Vle T T') (s : Cut) :
    groupValue B g T s ≤ groupValue B g T' s := by
  unfold groupValue
  refine sum_le_sum fun a _ => sum_le_sum fun good _ => sum_le_sum fun m _ => ?_
  refine List.sum_le_sum fun v _ => ?_
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  split_ifs
  · refine mul_le_mul' (sum_le_sum fun i _ => mul_le_mul' le_rfl ?_) le_rfl
    exact returns_mono B g h _ _ _ _ _ _
  · exact le_rfl

theorem kernel_mono : Mono (kernel B) := by
  intro T T' h s
  unfold kernel
  exact List.sum_le_sum fun g _ => groupValue_mono B g h s

/-! ### Seed and entry -/

/-- The terminal vector: `k` specified centers and `h` further ordered names at cut 36, all other
windows empty (`alias29_virtual`). -/
def seed (virt : ℕ → ℕ → ℚ≥0) : Vec Cut ℚ≥0 := fun s =>
  if s.a = 0 ∧ s.c = 0 ∧ s.d = 0 then virt s.k s.u else 0

/-- The states within the name capacity. -/
def states (cap : ℕ) : Finset Cut :=
  (range (cap + 1) ×ˢ range (cap + 1) ×ˢ range (cap + 1) ×ˢ range (cap + 1) ×ˢ range (cap + 1)).image
    fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

/-- Entry weight of a state: the unordered incoming centers (`1 / k !`) and a weight in the two
degrees kept by `wave`: names of the latest word including its centers, and older names. -/
def waveWt (w : ℕ → ℕ → ℚ≥0) (s : Cut) : ℚ≥0 := w (s.k + s.a) (s.u + s.c + s.d) * (s.k.factorial : ℚ≥0)⁻¹

def entry (cap : ℕ) (w : ℕ → ℕ → ℚ≥0) (V : Vec Cut ℚ≥0) : ℚ≥0 := EntryMix (states cap) (waveWt w) V

/-- **The row bound.**  A list of stored vectors that is valid block by block from the terminal
vector dominates the exact fold under the entry weights.  `bs` lists the cuts, first block first
(`[32, 28]` for the incomplete interior charge). -/
theorem rowBound (blocks : ℕ → Block) (bs : List ℕ) (cap : ℕ) (w : ℕ → ℕ → ℚ≥0) {Seed Top : Vec Cut ℚ≥0}
    (r : Reach (fun b => kernel (blocks b)) bs Seed Top) :
    entry cap w (foldVal (fun b => kernel (blocks b)) bs Seed) ≤ entry cap w Top :=
  fold_bound _ (fun b => kernel_mono (blocks b)) bs (states cap) (waveWt w) (fun _ _ => zero_le) r

#print axioms phi_le
#print axioms kernel_mono
#print axioms rowBound

end Uniform2754.IncompleteBlockFold
