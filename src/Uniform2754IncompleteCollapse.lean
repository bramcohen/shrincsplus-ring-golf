import Uniform2754IncompleteBlockFold
/-!
The last block of the Incomplete suffix fold, summed straight into the entry (judeallred-f1, CH40b).

`wave(b)` in `pack_join_incomp.py` reads the vector at cut 28 only through
`Σ_{k + a = I, u + c + d = J} T / k!`, which is `entry` of `IncompleteBlockFold` with a weight `w I J`.
So the last block never has to be stored: `entry_kernel_le` bounds the entry of one block by
`collapsed`, a sum over the block's own indices (group, word size `a`, good flag, failure mask,
monomial, older names `x, y, z`, incoming centers `k`) in which every target state is replaced by
its two entry degrees `(a + e, j - e + x + y + z)` and the divisor `k !`.  With the cut-32 vector
stored and checked as an ordinary `Reach` step, `entry_fold_le` bounds the whole two-block chain.

Numerically (load 28, binary64, evidence only) the collapsed cut-28 block reproduces `wave(28)` to a
relative 1.2e-12 and the 482 μG line exactly, with about 12M nonzero multiply-adds against 345M for
the stored cut-28 vector of 40,518 states.
-/
namespace Uniform2754.IncompleteCollapse

open Finset BlockFold IncompleteBlockFold

variable (B : Block) (g : Group)

/-- One penalty group of a block, read through the entry weight `w`. -/
def collapsedGroup (w : ℕ → ℕ → ℚ≥0) (T : Vec Cut ℚ≥0) : ℚ≥0 :=
  ∑ a ∈ range (B.cap + 1), ∑ good : Bool, ∑ m ∈ range 16,
    ((g.mons good m a).map fun v =>
      ∑ x ∈ range (B.cap + 1), ∑ y ∈ range (B.cap + 1), ∑ z ∈ range (B.cap + 1),
        ∑ k ∈ range (a + 1),
          if v.j + a ≤ B.cap ∧ v.l ≤ min g.hi (B.cap - a) ∧ k ≤ a ∧ x + y + z + v.j + a ≤ B.cap then
            w (a + v.e) (v.j - v.e + x + y + z) * (k.factorial : ℚ≥0)⁻¹ *
              ((∑ i ∈ range (a + 1), B.word good m k (a - k) i * returns B g T a v.l i x y z) * v.w)
          else 0).sum

/-- One block read through the entry weight `w`: the sum of its penalty groups. -/
def collapsed (w : ℕ → ℕ → ℚ≥0) (T : Vec Cut ℚ≥0) : ℚ≥0 :=
  (B.groups.map fun g => collapsedGroup B g w T).sum

/-- A finite sum commutes with the sum of a list. -/
theorem sum_list_comm {ι κ : Type} (S : Finset ι) (L : List κ) (f : ι → κ → ℚ≥0) :
    ∑ s ∈ S, (L.map (f s)).sum = (L.map fun v => ∑ s ∈ S, f s v).sum := by
  induction L with
  | nil => simp
  | cons v L ih => simp [sum_add_distrib, ih]

/-- **The collapse.**  Summing over states `s` a term that is nonzero only at the target of its
own center count `s.k` costs at most one term per center count. -/
theorem collapse_aux (S : Finset Cut) (wt : Cut → ℚ≥0) (A : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (tgt : ℕ → Cut) (term : ℕ → ℚ≥0) (hP : ∀ k, P k → k ≤ A) :
    ∑ s ∈ S, wt s * (if P s.k ∧ tgt s.k = s then term s.k else 0)
      ≤ ∑ k ∈ range (A + 1), if P k then wt (tgt k) * term k else 0 := by
  calc ∑ s ∈ S, wt s * (if P s.k ∧ tgt s.k = s then term s.k else 0)
      ≤ ∑ s ∈ S, ∑ k ∈ range (A + 1), if tgt k = s then (if P k then wt (tgt k) * term k else 0) else 0 := by
        refine sum_le_sum fun s _ => ?_
        split_ifs with h
        · obtain ⟨hp, ht⟩ := h
          have hk : s.k ∈ range (A + 1) := mem_range.mpr (Nat.lt_succ_of_le (hP _ hp))
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k =>
            if tgt k = s then (if P k then wt (tgt k) * term k else 0) else 0) (fun _ _ => zero_le) hk)
          simp [ht, hp]
        · simp
    _ = ∑ k ∈ range (A + 1), ∑ s ∈ S, if tgt k = s then (if P k then wt (tgt k) * term k else 0) else 0 :=
        sum_comm
    _ ≤ ∑ k ∈ range (A + 1), if P k then wt (tgt k) * term k else 0 := by
        refine sum_le_sum fun k _ => ?_
        rw [sum_ite_eq]
        split_ifs <;> simp

/-- The entry weight of a target state, in the two degrees and the divisor. -/
theorem waveWt_target (w : ℕ → ℕ → ℚ≥0) {k a : ℕ} (v : Mon) (x y z : ℕ) (hk : k ≤ a) :
    waveWt w (target B k a v x y z) = w (a + v.e) (v.j - v.e + x + y + z) * (k.factorial : ℚ≥0)⁻¹ := by
  unfold waveWt target
  cases B.merge <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> congr 2 <;> omega

/-- One group of one block, through the entry. -/
theorem entry_group_le (S : Finset Cut) (w : ℕ → ℕ → ℚ≥0) (T : Vec Cut ℚ≥0) :
    ∑ s ∈ S, waveWt w s * groupValue B g T s ≤ collapsedGroup B g w T := by
  unfold groupValue collapsedGroup
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun good _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun m _ => ?_
  simp_rw [← List.sum_map_mul_left]
  rw [sum_list_comm]
  refine List.sum_le_sum fun v _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  have key := collapse_aux S (waveWt w) a
    (fun k => v.j + a ≤ B.cap ∧ v.l ≤ min g.hi (B.cap - a) ∧ k ≤ a ∧ x + y + z + v.j + a ≤ B.cap)
    (fun k => target B k a v x y z)
    (fun k => (∑ i ∈ range (a + 1), B.word good m k (a - k) i * returns B g T a v.l i x y z) * v.w)
    (fun k h => h.2.2.1)
  simp only [and_assoc] at key
  refine key.trans (le_of_eq (sum_congr rfl fun k _ => ?_))
  split_ifs with h
  · rw [waveWt_target B w v x y z h.2.2.1, mul_assoc]
  · rfl

/-- **The key lemma.**  The entry of one block is at most its collapsed sum. -/
theorem entry_kernel_le (cap : ℕ) (w : ℕ → ℕ → ℚ≥0) (T : Vec Cut ℚ≥0) :
    entry cap w (kernel B T) ≤ collapsed B w T := by
  unfold entry EntryMix kernel collapsed
  simp_rw [← List.sum_map_mul_left]
  rw [sum_list_comm]
  exact List.sum_le_sum fun g _ => entry_group_le B g _ w T

/-- **The chain.**  A cut-32 vector `Top` valid from the seed bounds the entry of the exact two-block
fold `[b32, b28]` by the collapsed last block on `Top`; the cut-28 vector is never stored. -/
theorem entry_fold_le (blocks : ℕ → Block) (b32 b28 cap : ℕ) (w : ℕ → ℕ → ℚ≥0) {Seed Top : Vec Cut ℚ≥0}
    (r : Reach (fun b => kernel (blocks b)) [b32] Seed Top) :
    entry cap w (foldVal (fun b => kernel (blocks b)) [b32, b28] Seed) ≤ collapsed (blocks b28) w Top := by
  have hv : Vle (foldVal (fun b => kernel (blocks b)) [b32] Seed) Top :=
    reach_dominates _ (fun b => kernel_mono (blocks b)) [b32] r
  have hm : Vle (kernel (blocks b28) (foldVal (fun b => kernel (blocks b)) [b32] Seed))
      (kernel (blocks b28) Top) := kernel_mono (blocks b28) _ _ hv
  calc entry cap w (foldVal (fun b => kernel (blocks b)) [b32, b28] Seed)
      = entry cap w (kernel (blocks b28) (foldVal (fun b => kernel (blocks b)) [b32] Seed)) := rfl
    _ ≤ entry cap w (kernel (blocks b28) Top) :=
        entryMix_mono _ _ (fun _ _ => zero_le) hm
    _ ≤ collapsed (blocks b28) w Top := entry_kernel_le _ cap w Top

#print axioms entry_kernel_le
#print axioms entry_fold_le

end Uniform2754.IncompleteCollapse
