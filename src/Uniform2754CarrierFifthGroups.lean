import Uniform2754CarrierFifthPiece

/-! The three demand ranges partition all censuses below the output
cutoff. The literal lists only have to supply the expected keys. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

abbrev Key := ℕ × ℕ × ℕ

def key (s : Segment n) : Key := (s.part.i,s.lo,s.hi)

def group (n lo hi : ℕ) := (List.range (n-lo)).map fun i => (i,lo,hi)

def keys (n : ℕ) := group n 0 5 ++ group n 6 12 ++ group n 13 (n-1)

def indicator (p : Census) (k : Key) :=
  if p.centers=k.1 ∧ k.2.1 ≤ Moments.demand p ∧ Moments.demand p ≤ k.2.2
  then (1 : ℚ) else 0

theorem group_sum (n lo hi : ℕ) (p : Census) (fit : p.load < n) :
    ((group n lo hi).map (indicator p)).sum =
      if lo ≤ Moments.demand p ∧ Moments.demand p ≤ hi then 1 else 0 := by
  have eq (m : ℕ) : ((List.range m).map fun i => indicator p (i,lo,hi)).sum =
      ∑ i ∈ range m, indicator p (i,lo,hi) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]
      simp
  rw [group,List.map_map]
  change ((List.range (n-lo)).map fun i => indicator p (i,lo,hi)).sum = _
  rw [eq]
  split
  · rename_i hit
    have h : p.centers < n-lo := by
      unfold Census.load at fit
      unfold Moments.demand at hit
      omega
    rw [sum_eq_single_of_mem _ (mem_range.mpr h)]
    · exact if_pos ⟨rfl,hit⟩
    · exact fun i _ ne => if_neg fun hg => ne hg.1.symm
  · rename_i miss
    exact sum_eq_zero fun _ _ => if_neg fun hg => miss hg.2

theorem keys_sum (n : ℕ) (p : Census) (fit : p.load < n) :
    ((keys n).map (indicator p)).sum = 1 := by
  simp only [keys,List.map_append,List.sum_append,group_sum _ _ _ _ fit]
  have lt : Moments.demand p < n := by
    unfold Census.load at fit
    unfold Moments.demand
    omega
  split_ifs <;> first | omega | norm_num

theorem counts (ss : List (Segment n)) (ok : ss.map key = keys n) (S : Step)
    (q : ℕ) (hq : q < n) (p : Census) (hp : p ∈ S.source) :
    (ss.map fun s => if p ∈ s.sources S q then (1:ℚ) else 0).sum =
      if p.load ≤ q then 1 else 0 := by
  by_cases live : p.load ≤ q
  · rw [if_pos live]
    conv_rhs => rw [← keys_sum n p (by omega),← ok,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    change (if p ∈ s.sources S q then (1:ℚ) else 0) = indicator p (key s)
    by_cases cond : s.containsState p
    · have hm : p ∈ s.sources S q := mem_filter.mpr ⟨hp,cond,live⟩
      rw [if_pos hm]
      exact (if_pos cond).symm
    · rw [if_neg (fun h => cond (mem_filter.mp h).2.1)]
      exact (if_neg cond).symm
  · simp [Segment.sources,live]

#print axioms counts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
