import Uniform2754ChainCompactRows
import Uniform2754ChainCompactFullSupply

/-! The only outcomes that can destroy the live-coordinate invariant
are at the tip of the triangular row. Test these cells directly on the
stored blob. This covers all roles, including zero rows. -/
namespace Uniform2754.ChainCompact.Coverage
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 200000

def tip (j k m r : ℕ) :=
  let n := k+m
  let read := End.rawAt n (Page.Rows.blob j k r m)
  (read 0 n == 0) &&
    (if (j=1 ∨ j=2) ∧ 0 < m then (read 0 (n-1) == 0) && (read 1 (n-1) == 0)
     else true)

def tipAt (j k : ℕ) :=
  (List.range (min 4 (8-k)+1)).all fun m =>
    [0,1,2,5,6].all (tip j k m)

def tips (j base : ℕ) := (List.range 3).all fun i => tipAt j (base+i)

def Sealed (j : ℕ) := tips j 0 = true ∧ tips j 3 = true ∧ tips j 6 = true

theorem tips0_0 : tips 0 0 = true := by decide +kernel
theorem tips0_3 : tips 0 3 = true := by decide +kernel
theorem tips0_6 : tips 0 6 = true := by decide +kernel
theorem tips1_0 : tips 1 0 = true := by decide +kernel
theorem tips1_3 : tips 1 3 = true := by decide +kernel
theorem tips1_6 : tips 1 6 = true := by decide +kernel
theorem tips2_0 : tips 2 0 = true := by decide +kernel
theorem tips2_3 : tips 2 3 = true := by decide +kernel
theorem tips2_6 : tips 2 6 = true := by decide +kernel
theorem tips3_0 : tips 3 0 = true := by decide +kernel
theorem tips3_3 : tips 3 3 = true := by decide +kernel
theorem tips3_6 : tips 3 6 = true := by decide +kernel
theorem tips4_0 : tips 4 0 = true := by decide +kernel
theorem tips4_3 : tips 4 3 = true := by decide +kernel
theorem tips4_6 : tips 4 6 = true := by decide +kernel
theorem tips5_0 : tips 5 0 = true := by decide +kernel
theorem tips5_3 : tips 5 3 = true := by decide +kernel
theorem tips5_6 : tips 5 6 = true := by decide +kernel

theorem sealed_rows (j : ℕ) (hj : j<6) : Sealed j := by
  interval_cases j
  · exact ⟨tips0_0,tips0_3,tips0_6⟩
  · exact ⟨tips1_0,tips1_3,tips1_6⟩
  · exact ⟨tips2_0,tips2_3,tips2_6⟩
  · exact ⟨tips3_0,tips3_3,tips3_6⟩
  · exact ⟨tips4_0,tips4_3,tips4_6⟩
  · exact ⟨tips5_0,tips5_3,tips5_6⟩

theorem tip_ok (j k m r : ℕ) (hj : j<6) (hk : k+m ≤ 8) (hm : m ≤ 4)
    (hr : r=0 ∨ ChainDetailed.marker r) : tip j k m r = true := by
  obtain ⟨a,b,c⟩ := sealed_rows j hj
  have one (base : ℕ) (ok : tips j base = true) (lo : base ≤ k) (hi : k < base+3) :
      tipAt j k = true := by
    have e := List.all_eq_true.mp ok (k-base) (List.mem_range.mpr (by omega))
    rwa [show base+(k-base)=k by omega] at e
  have row : tipAt j k = true := by
    by_cases h : k<3
    · exact one 0 a (by omega) (by omega)
    by_cases h' : k<6
    · exact one 3 b (by omega) (by omega)
    exact one 6 c (by omega) (by omega)
  have e := List.all_eq_true.mp row m (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp e r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)

theorem outcome_bound (j k m r : ℕ) (hj : j<6) (hk : k+m ≤ 8) (hm : m ≤ 4)
    (hr : r=0 ∨ ChainDetailed.marker r) (o : Mix.Outcome)
    (ho : o ∈ End.cells (k+m) (Page.Rows.blob j k r m)) :
    o.b < k+m ∧ ((j=1 ∨ j=2) → 0 < m → o.b+1 < k+m) := by
  obtain ⟨le,eq,nz⟩ := (End.member ..).mp ho
  rw [eq] at nz
  have v := tip_ok j k m r hj hk hm hr
  simp only [tip,Bool.and_eq_true,beq_iff_eq] at v
  have lt : o.b < k+m := by
    by_contra h
    rw [show o.a=0 by omega,show o.b=k+m by omega] at nz
    exact nz v.1
  refine ⟨lt,?_⟩
  intro narrow pos
  have e := v.2
  rw [if_pos ⟨narrow,pos⟩] at e
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  by_contra h
  rw [show o.b=k+m-1 by omega] at nz
  rcases (show o.a=0 ∨ o.a=1 by omega) with a|a
  · rw [a] at nz
    exact nz e.1
  · rw [a] at nz
    exact nz e.2

#print axioms outcome_bound
end Uniform2754.ChainCompact.Coverage
