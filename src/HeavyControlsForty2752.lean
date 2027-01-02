import HeavyRates2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {v : Population k n j x}
variable {b y : Bucket n}

theorem select_nn (v : Population k n j x) (s m : ℕ) (i : Fin n) :
    0 ≤ (Census.actualEntry s m v i).selected := by
  change 0 ≤ if i ∈ active v s m then v.unit i else 0
  split
  · exact v.rateNN i
  · exact le_rfl

theorem select_nc (s m : ℕ) (i : Fin n) (h : (Census.actualEntry s m v i).selected ≠ 0) :
    i ∉ v.C := by
  change (if i ∈ active v s m then v.unit i else 0) ≠ 0 at h
  by_cases e : i ∈ active v s m
  · exact (mem_filter.mp e).2.1
  · simp [e] at h

def lanes40 (v : Population k n j x) (i : Fin n) : Lane :=
  let a := 1/(2:ℚ)^(40-(j+1))
  if i ∈ v.C then ⟨1-a,a,0⟩
  else ⟨1,joinCap j (begins v i),extraCap j (begins v i)⟩

open Fourth.Batch40 in
theorem controls40 (gen : generated v b) (hit : Reentry.Uniform2754.HighSource.history v.H y)
    (lo : 36 ≤ j) (hi : j < 40) (m : ℕ) :
    Controls (Census.actualEntry 40 m v) (lanes40 v) := by
  refine ⟨fun i => ratePos v i none,fun i => premiumNN v i true,
    fun i => mul_nonneg (ratePos v i none) (premiumNN v i false),?_,?_,?_,
    select_nn v 40 m,?_⟩
  · intro i
    change plainRate v i none ≤ _
    by_cases c : i ∈ v.C <;> simp [plainRate,lanes40,c]
  · intro i
    change Fourth.Batch40.premium v i true ≤ _
    by_cases c : i ∈ v.C
    · have sep := Finset.disjoint_left.mp v.separate c
      have nr : i ∉ v.R := fun h => sep (mem_union_left _ h)
      have nu : i ∉ v.U := fun h => sep (mem_union_right _ h)
      simp [Fourth.Batch40.premium,canJoin,nr,nu,lanes40,c,begins,
        min_eq_right (by omega : 40-(j+1) ≤ 11)]
    · simp only [Fourth.Batch40.premium,if_true,lanes40,if_neg c]
      split
      · next h => exact join_cap gen hit lo (by omega) 40 (by simp [hi]) i c h
      · unfold joinCap
        split <;> norm_num
  · intro i
    change plainRate v i none * Fourth.Batch40.premium v i false ≤ _
    by_cases c : i ∈ v.C
    · simp [plainRate,Fourth.Batch40.premium,c,lanes40]
    · simpa [plainRate,Fourth.Batch40.premium,c,lanes40] using
        (base_cap lo (by omega) i (v:=v) c)
  · intro i h
    simp [lanes40,select_nc 40 m i h]

#print axioms select_nn
#print axioms select_nc
#print axioms controls40
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
