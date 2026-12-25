import Uniform2752TopCombine
import Uniform2752TopScan -- origin/main (heap rows, tally)
import Uniform2752TopCaps
set_option autoImplicit false
namespace Uniform2752.TopTape
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Caps ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Uniform2752.Residues Finset
open Uniform2752.Clash (Limb limb residue)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
/-- Transfer of a `pT` certificate on `Fin m` to the limb event at `l = 120`. -/
theorem failed120 {m n T e : ℕ} (pos : 0 < m) (small : n ≤ 16000)
    (ratio : ((131*2^120/m+1)*(2^64/131+1)*m)*2^40 ≤ (2^40+1)*(2^64*2^120))
    (cert : pT (Fin m) n n T ≤ 1023 / 2 ^ (e+10)) :
    Failed 120 m n T pos ≤ 4093 / 2^(e+12) :=
  transfer (l := 120) (hm := pos) (hn := small) (ratio := ratio) (h := cert)

theorem red1_140 : Failed 120 256 1492 7183 (by decide) ≤ 4093 / 2^(140+12) :=
  failed120 (e := 140) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair1).1)
theorem red1_100 : Failed 120 256 1490 7183 (by decide) ≤ 4093 / 2^(100+12) :=
  failed120 (e := 100) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair1).2)
theorem red2_140 : Failed 120 128 543 1492 (by decide) ≤ 4093 / 2^(140+12) :=
  failed120 (e := 140) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair2).1)
theorem red2_100 : Failed 120 128 541 1492 (by decide) ≤ 4093 / 2^(100+12) :=
  failed120 (e := 100) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair2).2)
theorem red3_140 : Failed 120 56 263 543 (by decide) ≤ 4093 / 2^(140+12) :=
  failed120 (e := 140) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair3).1)
theorem red3_100 : Failed 120 56 261 543 (by decide) ≤ 4093 / 2^(100+12) :=
  failed120 (e := 100) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair3).2)
theorem red4_140 : Failed 120 32 180 263 (by decide) ≤ 4093 / 2^(140+12) :=
  failed120 (e := 140) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair4).1)
theorem red4_100 : Failed 120 32 178 263 (by decide) ≤ 4093 / 2^(100+12) :=
  failed120 (e := 100) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair4).2)
theorem red5_140 : Failed 120 16 144 180 (by decide) ≤ 4093 / 2^(140+12) :=
  failed120 (e := 140) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair5).1)
theorem red5_100 : Failed 120 16 142 180 (by decide) ≤ 4093 / 2^(100+12) :=
  failed120 (e := 100) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair5).2)
theorem red6_140 : Failed 120 16 140 144 (by decide) ≤ 4093 / 2^(140+12) :=
  failed120 (e := 140) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair6).1)
theorem red6_100 : Failed 120 16 138 144 (by decide) ≤ 4093 / 2^(100+12) :=
  failed120 (e := 100) (pos := by decide) (small := by decide) (ratio := by decide +kernel)
    (cert := (Uniform2752.Top.pair6).2)
def tip5 : Shp := .tip 5
theorem tip5_paid : Paid tip5 0 := leaf _
theorem cost0 : Local 19 7183 1 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact ordinary (hb := by decide) (hx := by decide) (c := s3_0)

theorem cost1 : Local 8 1492 7183 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=256) (pos := by decide) (lab := by intro x; rfl) (small := by decide)
    (d := red1_140) (d' := red1_100)
theorem cost2 : Local 7 543 1492 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=128) (pos := by decide) (lab := by intro x; rfl) (small := by decide)
    (d := red2_140) (d' := red2_100)
theorem cost3 : Local 6 263 543 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=56) (pos := by decide) (lab := by intro x; rfl) (small := by decide)
    (d := red3_140) (d' := red3_100)
theorem cost4 : Local 5 180 263 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=32) (pos := by decide) (lab := by intro x; rfl) (small := by decide)
    (d := red4_140) (d' := red4_100)
theorem cost5 : Local 4 144 180 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=16) (pos := by decide) (lab := by intro x; rfl) (small := by decide)
    (d := red5_140) (d' := red5_100)
theorem cost6 : Local 4 140 144 ((4:ℝ)/2^142) := by
  rw [show (4:ℝ)/2^142=1/2^140 by norm_num]
  exact mixed (m:=16) (pos := by decide) (lab := by intro x; rfl) (small := by decide)
    (d := red6_140) (d' := red6_100)
theorem zeroCost {n t : ℕ} (hc : n ≤ 64) (a : t ≤ n*(n-2)) (b : t ≤ (n-1)*(n-1))
    (c : t ≤ n*n) : Local 0 n t (((1:ℕ):ℝ)/2^142) :=
  ordinary (hb := by decide) (hx := by decide)
    (c := (jt_zero _ (by positivity) le_rfl n t hc a b c).trans (by norm_num))
def join0 : Shp := .join 0 13 tip5 tip5
theorem join0_paid : Paid join0 1 :=
  combine (z:=1) (hl := tip5_paid) (hr := tip5_paid) (hc := rfl) (cost := (zeroCost (n:=5) (t:=13) (by decide) (by decide) (by decide) (by decide)))
def join1 : Shp := .join 0 140 join0 join0
theorem join1_paid : Paid join1 3 :=
  combine (z:=1) (hl := join0_paid) (hr := join0_paid) (hc := rfl) (cost := (zeroCost (n:=13) (t:=140) (by decide) (by decide) (by decide) (by decide)))
def join2 : Shp := .join 4 144 join1 join1
theorem join2_paid : Paid join2 10 :=
  combine (z:=4) (hl := join1_paid) (hr := join1_paid) (hc := rfl) (cost := cost6)
def join3 : Shp := .join 4 180 join2 join2
theorem join3_paid : Paid join3 24 :=
  combine (z:=4) (hl := join2_paid) (hr := join2_paid) (hc := rfl) (cost := cost5)
def join4 : Shp := .join 5 263 join3 join3
theorem join4_paid : Paid join4 52 :=
  combine (z:=4) (hl := join3_paid) (hr := join3_paid) (hc := rfl) (cost := cost4)
def join5 : Shp := .join 6 543 join4 join4
theorem join5_paid : Paid join5 108 :=
  combine (z:=4) (hl := join4_paid) (hr := join4_paid) (hc := rfl) (cost := cost3)
def join6 : Shp := .join 7 1492 join5 join5
theorem join6_paid : Paid join6 220 :=
  combine (z:=4) (hl := join5_paid) (hr := join5_paid) (hc := rfl) (cost := cost2)
def join7 : Shp := .join 8 7183 join6 join6
theorem join7_paid : Paid join7 444 :=
  combine (z:=4) (hl := join6_paid) (hr := join6_paid) (hc := rfl) (cost := cost1)
def join8 : Shp := .join 0 14 tip5 tip5
theorem join8_paid : Paid join8 1 :=
  combine (z:=1) (hl := tip5_paid) (hr := tip5_paid) (hc := rfl) (cost := (zeroCost (n:=5) (t:=14) (by decide) (by decide) (by decide) (by decide)))
def join9 : Shp := .join 0 144 join8 join8
theorem join9_paid : Paid join9 3 :=
  combine (z:=1) (hl := join8_paid) (hr := join8_paid) (hc := rfl) (cost := (zeroCost (n:=14) (t:=144) (by decide) (by decide) (by decide) (by decide)))
def join10 : Shp := .join 4 180 join2 join9
theorem join10_paid : Paid join10 17 :=
  combine (z:=4) (hl := join2_paid) (hr := join9_paid) (hc := rfl) (cost := cost5)
def join11 : Shp := .join 5 263 join3 join10
theorem join11_paid : Paid join11 45 :=
  combine (z:=4) (hl := join3_paid) (hr := join10_paid) (hc := rfl) (cost := cost4)
def join12 : Shp := .join 6 543 join4 join11
theorem join12_paid : Paid join12 101 :=
  combine (z:=4) (hl := join4_paid) (hr := join11_paid) (hc := rfl) (cost := cost3)
def join13 : Shp := .join 4 180 join9 join9
theorem join13_paid : Paid join13 10 :=
  combine (z:=4) (hl := join9_paid) (hr := join9_paid) (hc := rfl) (cost := cost5)
def join14 : Shp := .join 5 263 join13 join13
theorem join14_paid : Paid join14 24 :=
  combine (z:=4) (hl := join13_paid) (hr := join13_paid) (hc := rfl) (cost := cost4)
def join15 : Shp := .join 6 543 join14 join14
theorem join15_paid : Paid join15 52 :=
  combine (z:=4) (hl := join14_paid) (hr := join14_paid) (hc := rfl) (cost := cost3)
def join16 : Shp := .join 7 1492 join12 join15
theorem join16_paid : Paid join16 157 :=
  combine (z:=4) (hl := join12_paid) (hr := join15_paid) (hc := rfl) (cost := cost2)
def join17 : Shp := .join 7 1492 join15 join15
theorem join17_paid : Paid join17 108 :=
  combine (z:=4) (hl := join15_paid) (hr := join15_paid) (hc := rfl) (cost := cost2)
def join18 : Shp := .join 8 7183 join16 join17
theorem join18_paid : Paid join18 269 :=
  combine (z:=4) (hl := join16_paid) (hr := join17_paid) (hc := rfl) (cost := cost1)
def root : Shp := .join 19 1 join7 join18
theorem root_paid : Paid root 717 :=
  combine (z:=4) (hl := join7_paid) (hr := join18_paid) (hc := rfl) (cost := cost0)

/-- The heap rows of `Uniform2752.Top.row` (origin/main, Uniform2752TopScan) that the tree above is built
from: modulus, child length, target. Position 1 is the root, 2 the next level, ..., 256 the first leaf join. -/
abbrev levelMatch (j modulus child target : ℕ) : Prop :=
  (Uniform2752.Top.row j).modulus = modulus ∧ (Uniform2752.Top.row j).child = child ∧
    (Uniform2752.Top.row j).target = target

theorem rows_match :
    levelMatch 1 524288 7183 1 ∧ levelMatch 2 256 1492 7183 ∧ levelMatch 4 128 543 1492 ∧
    levelMatch 8 56 263 543 ∧ levelMatch 16 32 180 263 ∧ levelMatch 32 16 144 180 ∧
    levelMatch 64 16 140 144 ∧ levelMatch 103 1 14 144 ∧ levelMatch 128 1 13 140 ∧
    levelMatch 206 1 5 14 ∧ levelMatch 256 1 5 13 := by
  decide

/-- The charge: the sum of the units of the 411 joins of main's heap is the `717` paid above. -/
theorem total_matches :
    Finset.sum Finset.univ (fun i : Uniform2752.Top.Site => (Uniform2752.Top.spec i).units) = 717 :=
  Uniform2752.Top.tally.2.2

def empty (o : Orc Node Ans root) := sel merkleNodeOf label root o = []

theorem emptyBound : pr empty ≤ (1:ℝ)/2^132 := by
  refine (pr_mono (Q:=fun o => ¬Fulln model root o) ?_).trans (root_paid.trans (by norm_num))
  intro o miss full
  have h := Fulln.card model full
  change 1 ≤ (sel merkleNodeOf label root o).toFinset.card at h
  unfold empty at miss
  rw [miss] at h
  simp at h
#print axioms failed120
#print axioms red1_140
#print axioms red1_100
#print axioms red2_140
#print axioms red2_100
#print axioms red3_140
#print axioms red3_100
#print axioms red4_140
#print axioms red4_100
#print axioms red5_140
#print axioms red5_100
#print axioms red6_140
#print axioms red6_100
#print axioms tip5_paid
#print axioms cost0
#print axioms cost1
#print axioms cost2
#print axioms cost3
#print axioms cost4
#print axioms cost5
#print axioms cost6
#print axioms zeroCost
#print axioms join0_paid
#print axioms join1_paid
#print axioms join2_paid
#print axioms join3_paid
#print axioms join4_paid
#print axioms join5_paid
#print axioms join6_paid
#print axioms join7_paid
#print axioms join8_paid
#print axioms join9_paid
#print axioms join10_paid
#print axioms join11_paid
#print axioms join12_paid
#print axioms join13_paid
#print axioms join14_paid
#print axioms join15_paid
#print axioms join16_paid
#print axioms join17_paid
#print axioms join18_paid
#print axioms root_paid
#print axioms rows_match
#print axioms total_matches
#print axioms emptyBound
end
end Uniform2752.TopTape
