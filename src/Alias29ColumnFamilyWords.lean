import Alias29JointBijection
import Alt131
/- Adapted from S2795/BudVSkip and the 2758 Match/BudCode. -/
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp Startup
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pre (htCarryT)
namespace Bud
open Counts
set_option maxHeartbeats 2200000
set_option maxRecDepth 25000
def wF (w : Nat) : Nat → Nat → Finset (List Nat)
  | 0, s => if s = 0 then {[]} else ∅
  | k + 1, s => (Finset.range w).biUnion fun d => if d ≤ s then (wF w k (s - d)).image (d :: ·) else ∅

theorem mem_wF (w : Nat) : ∀ k s v, v ∈ wF w k s ↔ HalfOK w k s v
  | 0, s, v => by
    rw [wF, HalfOK]
    split_ifs with h
    · rw [Finset.mem_singleton]; constructor
      · rintro rfl; simp [h]
      · rintro ⟨h1, -, -⟩; exact List.length_eq_zero_iff.mp h1
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨h1, -, h3⟩
      rw [List.length_eq_zero_iff.mp h1] at h3; exact h h3.symm
  | k + 1, s, v => by
    rw [wF, Finset.mem_biUnion]
    constructor
    · rintro ⟨d, hd, hv⟩
      split_ifs at hv with h
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨h1, h2, h3⟩ := (mem_wF w k _ t).mp ht
        refine ⟨by simp [h1], fun x hx => ?_, by rw [List.sum_cons, h3]; omega⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Finset.mem_range.mp hd
        · exact h2 x hx
      · simp at hv
    · rintro ⟨h1, h2, h3⟩
      cases v with
      | nil => simp at h1
      | cons d t =>
        rw [List.sum_cons] at h3
        refine ⟨d, Finset.mem_range.mpr (h2 d (by simp)), ?_⟩
        rw [if_pos (by omega)]
        refine Finset.mem_image_of_mem _ ((mem_wF w k _ t).mpr ⟨by simpa using h1, fun x hx => h2 x (by simp [hx]), by omega⟩)

/-- Words with exactly `j` digits `u`, the largest one. -/
def wG (u j k s : Nat) : Nat := ((wF (u + 1) k s).filter fun v => v.count u = j).card

theorem wG_succ (u j k s : Nat) : wG u j (k + 1) s =
    (∑ d ∈ Finset.range u, if d ≤ s then wG u j k (s - d) else 0) + if u ≤ s then (if j = 0 then 0 else wG u (j - 1) k (s - u)) else 0 := by
  rw [wG, wF, Finset.filter_biUnion, Finset.card_biUnion]
  · rw [Finset.sum_range_succ]
    have key : ∀ d, (Finset.filter (fun v : List Nat => v.count u = j) (if d ≤ s then (wF (u + 1) k (s - d)).image (d :: ·) else ∅)).card =
        if d ≤ s then ((wF (u + 1) k (s - d)).filter fun v => (d :: v).count u = j).card else 0 := by
      intro d
      split_ifs
      · rw [Finset.filter_image, Finset.card_image_of_injective _ (List.cons_injective)]
      · rfl
    simp only [key]
    congr 1
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd := Finset.mem_range.mp hd
      simp only [wG, List.count_cons_of_ne (show d ≠ u by omega)]
    · have e : ∀ v : List Nat, (u :: v).count u = v.count u + 1 := fun v => List.count_cons_self
      simp only [wG, e]
      split_ifs with h1 h2
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; omega
      · exact congrArg Finset.card (Finset.filter_congr fun v _ => by omega)
      · rfl
  · intro d _ d' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    have h := (Finset.mem_filter.mp hv).1
    have h' := (Finset.mem_filter.mp hv').1
    split_ifs at h with h1
    · split_ifs at h' with h2
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨t', -, e⟩ := Finset.mem_image.mp h'
        exact hne (List.cons.inj e).1.symm
      · exact Finset.notMem_empty _ h'
    · exact Finset.notMem_empty _ h

theorem wG_eq (u : Nat) : ∀ k j s, wG u j k s = if j * u ≤ s then k.choose j * cntW u (k - j) (s - j * u) else 0
  | 0, j, s => by
    rw [wG, wF]
    cases j with
    | zero => by_cases h : s = 0 <;> simp [h, cntW, Finset.filter_singleton]
    | succ j => by_cases h : s = 0 <;> simp [h, Finset.filter_singleton]
  | k + 1, 0, s => by
    rw [wG_succ]
    simp only [wG_eq u k, Nat.zero_mul, Nat.zero_le, if_true, Nat.choose_zero_right, Nat.one_mul, Nat.sub_zero, ite_self, Nat.add_zero, cntW]
  | k + 1, j + 1, s => by
    rw [wG_succ]
    simp only [wG_eq u k, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, Nat.succ_mul, Nat.choose_succ_succ, Nat.add_sub_add_right]
    by_cases hs : j * u + u ≤ s
    · rw [if_pos hs, if_pos (by omega), if_pos (by omega), Nat.add_mul, Nat.add_comm, show s - u - j * u = s - (j * u + u) by omega]
      congr 1
      by_cases hk : j + 1 ≤ k
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [show j + 1 + m - j = m + 1 by omega, cntW, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : d ≤ s - (j * u + u)
        · rw [if_pos hd, if_pos (by omega), if_pos (by omega), show j + 1 + m - (j + 1) = m by omega,
            show s - d - (j * u + u) = s - (j * u + u) - d by omega]
        · rw [if_neg hd, Nat.mul_zero]
          split_ifs <;> first | rfl | omega
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [if_neg hs, Finset.sum_eq_zero, Nat.zero_add]
      · split_ifs <;> first | rfl | omega
      · intro d _; split_ifs <;> first | rfl | omega

theorem row_getD {w : Nat} (hw : 0 < w) (V k s : Nat) (hs : s ≤ V) : (cntRow w V k).getD s 0 = cntW w k s := by
  rw [cntRow_eq hw, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by omega)]; simp


#print axioms wG_eq

end Bud
end Alias29.Images.FieldTree.Sr
