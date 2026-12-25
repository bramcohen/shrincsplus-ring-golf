import Uniform2753TopCombine
namespace Uniform2753.Top
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Caps ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Uniform2753.Residues Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
def tip5 : Shp := .tip 5
theorem tip5_paid : Paid tip5 0 := leaf _
theorem cost0 : Local 19 7183 1 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact ordinary (by decide) (by decide) s3_0

theorem cost1 : Local 8 1492 7183 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=256) (by decide) (by intro x; rfl) (by decide)
    (reduced_pair3_1_140 120 (by decide)) (reduced_pair3_1_100 120 (by decide))
theorem cost2 : Local 7 543 1492 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=128) (by decide) (by intro x; rfl) (by decide)
    (reduced_pair3_2_140 120 (by decide)) (reduced_pair3_2_100 120 (by decide))
theorem cost3 : Local 6 263 543 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=56) (by decide) (by intro x; rfl) (by decide)
    (reduced_pair3_3_140 120 (by decide)) (reduced_pair3_3_100 120 (by decide))
theorem cost4 : Local 5 180 263 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=32) (by decide) (by intro x; rfl) (by decide)
    (reduced_pair3_4_140 120 (by decide)) (reduced_pair3_4_100 120 (by decide))
theorem cost5 : Local 4 144 180 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=16) (by decide) (by intro x; rfl) (by decide)
    (reduced_pair3_5_140 120 (by decide)) (reduced_pair3_5_100 120 (by decide))
theorem cost6 : Local 4 140 144 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=16) (by decide) (by intro x; rfl) (by decide)
    (reduced_pair3_6_140 120 (by decide)) (reduced_pair3_6_100 120 (by decide))
theorem zeroCost {n t : ℕ} (hc : n ≤ 64) (a : t ≤ n*(n-2)) (b : t ≤ (n-1)*(n-1))
    (c : t ≤ n*n) : Local 0 n t (((1:ℕ):ℝ)/2^142) :=
  ordinary (by decide) (by decide)
    ((jt_zero _ (by positivity) le_rfl n t hc a b c).trans (by norm_num))
def join0 : Shp := .join 0 13 tip5 tip5
theorem join0_paid : Paid join0 1 :=
  combine (z:=1) tip5_paid tip5_paid rfl (zeroCost (n:=5) (t:=13) (by decide) (by decide) (by decide) (by decide))
def join1 : Shp := .join 0 140 join0 join0
theorem join1_paid : Paid join1 3 :=
  combine (z:=1) join0_paid join0_paid rfl (zeroCost (n:=13) (t:=140) (by decide) (by decide) (by decide) (by decide))
def join2 : Shp := .join 4 144 join1 join1
theorem join2_paid : Paid join2 10 :=
  combine (z:=4) join1_paid join1_paid rfl cost6
def join3 : Shp := .join 4 180 join2 join2
theorem join3_paid : Paid join3 24 :=
  combine (z:=4) join2_paid join2_paid rfl cost5
def join4 : Shp := .join 5 263 join3 join3
theorem join4_paid : Paid join4 52 :=
  combine (z:=4) join3_paid join3_paid rfl cost4
def join5 : Shp := .join 6 543 join4 join4
theorem join5_paid : Paid join5 108 :=
  combine (z:=4) join4_paid join4_paid rfl cost3
def join6 : Shp := .join 7 1492 join5 join5
theorem join6_paid : Paid join6 220 :=
  combine (z:=4) join5_paid join5_paid rfl cost2
def join7 : Shp := .join 8 7183 join6 join6
theorem join7_paid : Paid join7 444 :=
  combine (z:=4) join6_paid join6_paid rfl cost1
def join8 : Shp := .join 0 14 tip5 tip5
theorem join8_paid : Paid join8 1 :=
  combine (z:=1) tip5_paid tip5_paid rfl (zeroCost (n:=5) (t:=14) (by decide) (by decide) (by decide) (by decide))
def join9 : Shp := .join 0 144 join8 join8
theorem join9_paid : Paid join9 3 :=
  combine (z:=1) join8_paid join8_paid rfl (zeroCost (n:=14) (t:=144) (by decide) (by decide) (by decide) (by decide))
def join10 : Shp := .join 4 180 join2 join9
theorem join10_paid : Paid join10 17 :=
  combine (z:=4) join2_paid join9_paid rfl cost5
def join11 : Shp := .join 5 263 join3 join10
theorem join11_paid : Paid join11 45 :=
  combine (z:=4) join3_paid join10_paid rfl cost4
def join12 : Shp := .join 6 543 join4 join11
theorem join12_paid : Paid join12 101 :=
  combine (z:=4) join4_paid join11_paid rfl cost3
def join13 : Shp := .join 4 180 join9 join9
theorem join13_paid : Paid join13 10 :=
  combine (z:=4) join9_paid join9_paid rfl cost5
def join14 : Shp := .join 5 263 join13 join13
theorem join14_paid : Paid join14 24 :=
  combine (z:=4) join13_paid join13_paid rfl cost4
def join15 : Shp := .join 6 543 join14 join14
theorem join15_paid : Paid join15 52 :=
  combine (z:=4) join14_paid join14_paid rfl cost3
def join16 : Shp := .join 7 1492 join12 join15
theorem join16_paid : Paid join16 157 :=
  combine (z:=4) join12_paid join15_paid rfl cost2
def join17 : Shp := .join 7 1492 join15 join15
theorem join17_paid : Paid join17 108 :=
  combine (z:=4) join15_paid join15_paid rfl cost2
def join18 : Shp := .join 8 7183 join16 join17
theorem join18_paid : Paid join18 269 :=
  combine (z:=4) join16_paid join17_paid rfl cost1
def root : Shp := .join 19 1 join7 join18
theorem root_paid : Paid root 717 :=
  combine (z:=4) join7_paid join18_paid rfl cost0

def empty (o : Orc Node Ans root) := sel merkleNodeOf label root o = []

theorem emptyBound : pr empty ≤ (1:ℝ)/2^132 := by
  refine (pr_mono (Q:=fun o => ¬Fulln model root o) ?_).trans (root_paid.trans (by norm_num))
  intro o miss full
  have h := Fulln.card model full
  change 1 ≤ (sel merkleNodeOf label root o).toFinset.card at h
  unfold empty at miss
  rw [miss] at h
  simp at h
#print axioms emptyBound
end
end Uniform2753.Top
