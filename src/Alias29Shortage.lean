import Alias29Check7668
import Alias29Check8298
import Alias29Check9318
import Alias29Check6839
import Alias29PortCaps
import Alias29Fees

namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Caps
open Alias29.SearchCost
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000

/-- The cost skeleton records the maximum child count at its root.
For shortage testing replace this marker with the actual offer target. -/
def fromShape : Shape → Shp
  | .tip r => .tip r
  | .node b n l r => .join b n (fromShape l) (fromShape r)
def target (i : ℕ) := if i < 3 then Alt131.mT i else if i = 3 then 1 else Alt131.mF
def tr (i : ℕ) := match shape i (Cycles.h i) 0 0 with
  | .tip r => Shp.tip r
  | .node b _ l r => Shp.join b (target i) (fromShape l) (fromShape r)
def sq : Shp → ℕ
  | .tip _ => 0
  | .join _ _ l r => sq l + sq r + (2*l.cap)^2
theorem checked : ∀ i < 7, wfb (tr i) = true ∧ sq (tr i) ≤ 2^40 ∧
    (tr i).cap = target i := by decide +kernel

theorem zero80 (m n : ℕ) (_hm : m ≤ 16000) (hn : n ≤ m*m) :
    pT (Fin (2^0)) m m n ≤ 1023 / 2 ^ (80+10) := by
  have e : ∀ p : (Fin m → Fin (2 ^ 0)) × (Fin m → Fin (2 ^ 0)), cnt p.1 p.2 = m * m := by
    intro p
    have e : ∀ q : Fin m × Fin m, p.1 q.1 = p.2 q.2 := fun q => Subsingleton.elim (α := Fin 1) _ _
    simp [cnt, e]
  rw [pT, pr_congr (Q := fun _ => False) fun p => by rw [e]; simpa using hn]
  norm_num [pr]

theorem jt_big (b m n e : ℕ) (hm : m ≤ 16000) (he : e ≤ 176) (h1 : pT (Fin (2 ^ b)) m m n ≤ 1023 / 2 ^ (e + 10))
    (h2 : pT (Fin (2 ^ b)) (m - 2) (m - 2) n ≤ 1023 / 2 ^ (100 + 10)) : jt (1 / 2 ^ 126) b m n ≤ 1 / 2 ^ e := by
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 16 := by
    have : 4 * m ≤ 2 ^ 16 := by omega
    exact_mod_cast this
  have e0 : 0 ≤ pE b m n := (pr_nonneg _).trans (le_max_left _ _)
  have a1 : (1 : ℝ) / 2 ^ 126 * pE b m n ≤ 1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10)) := mul_le_mul_of_nonneg_left ((pE_le b m n).trans h2) (by positivity)
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 126 * pE b m n) ≤ (2 ^ 16) ^ 2 * (1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10))) :=
    (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (by gcongr)
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  have a4 : (2 ^ 16 : ℝ) ^ 2 * (1 / 2 ^ 126 * (1023 / 2 ^ (100 + 10))) + (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ 1 / 2 ^ (176 + 10) := by norm_num
  have a5 : (1 : ℝ) / 2 ^ (176 + 10) ≤ 1 / 2 ^ (e + 10) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have a6 : (1 : ℝ) / 2 ^ e = 1023 / 2 ^ (e + 10) + 1 / 2 ^ (e + 10) := by rw [pow_add]; field_simp; norm_num
  unfold jt
  linarith

/-- `jt_big` for a search that may fail more often: no second certificate. -/
theorem jt_small (b m n e : ℕ) (hm : m ≤ 16000) (he : e ≤ 80) (h1 : pT (Fin (2 ^ b)) m m n ≤ 1023 / 2 ^ (e + 10)) : jt (1 / 2 ^ 126) b m n ≤ 1 / 2 ^ e := by
  have hm' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 16 := by
    have : 4 * m ≤ 2 ^ 16 := by omega
    exact_mod_cast this
  have p1 : pE b m n ≤ 1 := (pE_le b m n).trans (by unfold pT; exact pr_le_one _)
  have e0 : 0 ≤ pE b m n := (pr_nonneg _).trans (le_max_left _ _)
  have a2 : ((4 * m : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 126 * pE b m n) ≤ (2 ^ 16) ^ 2 * (1 / 2 ^ 126 * 1) := by gcongr
  have a3 : ((4 * m : ℕ) : ℝ) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 := by gcongr
  have a4 : (2 ^ 16 : ℝ) ^ 2 * (1 / 2 ^ 126 * 1) + (2 ^ 16) ^ 4 * (1 / 2 ^ 126) ^ 2 ≤ 1 / 2 ^ (80 + 10) := by norm_num
  have a5 : (1 : ℝ) / 2 ^ (80 + 10) ≤ 1 / 2 ^ (e + 10) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have a6 : (1 : ℝ) / 2 ^ e = 1023 / 2 ^ (e + 10) + 1 / 2 ^ (e + 10) := by rw [pow_add]; field_simp; norm_num
  unfold jt
  linarith

theorem s3_0 : jt (1 / 2 ^ 126) 19 7183 1 ≤ 1 / 2 ^ 140 :=
  jt_big 19 7183 1 140 (by norm_num) (by norm_num) (ckRoot_sound 19 7183 18195737869231482528 140 (by decide +kernel))
    (ckRoot_sound 19 7181 18195807280661565945 100 (by decide +kernel))
theorem s3_1 : jt (1 / 2 ^ 126) 8 1492 7183 ≤ 1 / 2 ^ 140 :=
  jt_big 8 1492 7183 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 8 1492 7182 44451 3642 52 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 8 1490 7182 44220 3645 52 100 (by decide +kernel))
theorem s3_2 : jt (1 / 2 ^ 126) 7 543 1492 ≤ 1 / 2 ^ 140 :=
  jt_big 7 543 1492 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 7 543 1491 35657 3319 47 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 7 541 1491 35387 3323 47 100 (by decide +kernel))
theorem s3_3 : jt (1 / 2 ^ 126) 6 274 543 ≤ 1 / 2 ^ 140 :=
  jt_big 6 274 543 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 6 274 542 38640 3129 49 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 6 272 542 38261 3131 49 100 (by decide +kernel))
theorem s3_4 : jt (1 / 2 ^ 126) 4 134 274 ≤ 1 / 2 ^ 140 :=
  jt_big 4 134 274 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 134 273 78615 3381 71 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 132 273 77554 3378 70 100 (by decide +kernel))
theorem s3_5 : jt (1 / 2 ^ 126) 4 115 134 ≤ 1 / 2 ^ 140 :=
  jt_big 4 115 134 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 115 133 65591 3172 64 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 113 133 64557 3166 63 100 (by decide +kernel))
theorem s3_6 : jt (1 / 2 ^ 126) 4 112 115 ≤ 1 / 2 ^ 140 :=
  jt_big 4 112 115 140 (by norm_num) (by norm_num) (ShrincsGolfCandidate.Match.Num.check_sound 4 112 114 63478 3123 62 140 (by decide +kernel))
    (ShrincsGolfCandidate.Match.Num.check_sound 4 110 114 62446 3117 62 100 (by decide +kernel))
theorem s3_z112 : jt (1 / 2 ^ 126) 0 12 112 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 112 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_z115 : jt (1 / 2 ^ 126) 0 12 115 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 115 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem node0_0 : jt (1 / 2 ^ 126) 0 10 92 ≤ 1 / 2 ^ 80 :=
  jt_small 0 10 92 80 (by decide) (by decide) (zero80 10 92 (by decide) (by decide))

theorem node0_1 : jt (1 / 2 ^ 126) 5 92 112 ≤ 1 / 2 ^ 40 :=
  jt_small 5 92 112 40 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 5 92 111 24322 2777 75 40 (by decide +kernel))

theorem node0_2 : jt (1 / 2 ^ 126) 5 112 201 ≤ 1 / 2 ^ 40 :=
  jt_small 5 112 201 40 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 5 112 200 29900 3051 79 40 (by decide +kernel))

theorem node0_3 : jt (1 / 2 ^ 126) 6 201 404 ≤ 1 / 2 ^ 40 :=
  jt_small 6 201 404 40 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 6 201 403 24521 3164 75 40 (by decide +kernel))

theorem node0_4 : jt (1 / 2 ^ 126) 7 404 966 ≤ 1 / 2 ^ 40 :=
  jt_small 7 404 966 40 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 7 404 965 22099 3366 73 40 (by decide +kernel))

theorem node0_5 : jt (1 / 2 ^ 126) 9 966 1473 ≤ 1 / 2 ^ 40 :=
  jt_small 9 966 1473 40 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 9 966 1472 10611 3392 66 40 (by decide +kernel))

theorem node0_6 : jt (1 / 2 ^ 126) 8 1473 7668 ≤ 1 / 2 ^ 40 :=
  jt_small 8 1473 7668 40 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 8 1473 7667 36391 3782 78 40 (by decide +kernel))

theorem node0_7 : jt (1 / 2 ^ 126) 6 7668 898520 ≤ 1 / 2 ^ 40 :=
  jt_small 6 7668 898520 40 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 6 7668 898519 977693 4072 538 40 ShrincsGolfCandidate.Match.Num.large7668)

theorem err0 : errF (1 / 2 ^ 126) (tr 0) ≤ (shortage 0 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(0, 10, 92, 1329227995784915872903807060280344576), (5, 92, 112, 1461501637330902918203684832716283019655932542976), (5, 112, 201, 1461501637330902918203684832716283019655932542976), (6, 201, 404, 1461501637330902918203684832716283019655932542976), (7, 404, 966, 1461501637330902918203684832716283019655932542976), (9, 966, 1473, 1461501637330902918203684832716283019655932542976), (8, 1473, 7668, 1461501637330902918203684832716283019655932542976), (6, 7668, 898520, 1461501637330902918203684832716283019655932542976)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node0_0.trans (by norm_num), node0_1.trans (by norm_num), node0_2.trans (by norm_num), node0_3.trans (by norm_num), node0_4.trans (by norm_num), node0_5.trans (by norm_num), node0_6.trans (by norm_num), node0_7.trans (by norm_num)⟩) _ 185610707941194811795328442986699630800019317063680 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem node1_0 : jt (1 / 2 ^ 126) 0 9 63 ≤ 1 / 2 ^ 80 :=
  jt_small 0 9 63 80 (by decide) (by decide) (zero80 9 63 (by decide) (by decide))

theorem node1_1 : jt (1 / 2 ^ 126) 4 63 72 ≤ 1 / 2 ^ 46 :=
  jt_small 4 63 72 46 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 4 63 71 35399 2838 83 46 (by decide +kernel))

theorem node1_2 : jt (1 / 2 ^ 126) 4 72 116 ≤ 1 / 2 ^ 46 :=
  jt_small 4 72 116 46 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 4 72 115 41015 3047 87 46 (by decide +kernel))

theorem node1_3 : jt (1 / 2 ^ 126) 5 116 206 ≤ 1 / 2 ^ 46 :=
  jt_small 5 116 206 46 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 5 116 205 31467 3042 80 46 (by decide +kernel))

theorem node1_4 : jt (1 / 2 ^ 126) 6 206 413 ≤ 1 / 2 ^ 46 :=
  jt_small 6 206 413 46 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 6 206 412 25808 3150 95 46 (by decide +kernel))

theorem node1_5 : jt (1 / 2 ^ 126) 7 413 990 ≤ 1 / 2 ^ 46 :=
  jt_small 7 413 990 46 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 7 413 989 23254 3346 95 46 (by decide +kernel))

theorem node1_6 : jt (1 / 2 ^ 126) 9 990 1534 ≤ 1 / 2 ^ 46 :=
  jt_small 9 990 1534 46 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 9 990 1533 11093 3374 95 46 (by decide +kernel))

theorem node1_7 : jt (1 / 2 ^ 126) 8 1534 8298 ≤ 1 / 2 ^ 46 :=
  jt_small 8 1534 8298 46 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 8 1534 8297 38675 3782 95 46 (by decide +kernel))

theorem node1_8 : jt (1 / 2 ^ 126) 0 9 72 ≤ 1 / 2 ^ 80 :=
  jt_small 0 9 72 80 (by decide) (by decide) (zero80 9 72 (by decide) (by decide))

theorem node1_9 : jt (1 / 2 ^ 126) 6 8298 1064219 ≤ 1 / 2 ^ 46 :=
  jt_small 6 8298 1064219 46 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 6 8298 1064218 1063745 4074 560 46 ShrincsGolfCandidate.Match.Num.large8298)

theorem err1 : errF (1 / 2 ^ 126) (tr 1) ≤ (shortage 1 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(0, 9, 63, 1329227995784915872903807060280344576), (4, 63, 72, 22835963083295358096932575511191922182123945984), (4, 72, 116, 22835963083295358096932575511191922182123945984), (5, 116, 206, 22835963083295358096932575511191922182123945984), (6, 206, 413, 22835963083295358096932575511191922182123945984), (7, 413, 990, 22835963083295358096932575511191922182123945984), (9, 990, 1534, 22835963083295358096932575511191922182123945984), (8, 1534, 8298, 22835963083295358096932575511191922182123945984), (0, 9, 72, 1329227995784915872903807060280344576), (6, 8298, 1064219, 22835963083295358096932575511191922182123945984)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node1_0.trans (by norm_num), node1_1.trans (by norm_num), node1_2.trans (by norm_num), node1_3.trans (by norm_num), node1_4.trans (by norm_num), node1_5.trans (by norm_num), node1_6.trans (by norm_num), node1_7.trans (by norm_num), node1_8.trans (by norm_num), node1_9.trans (by norm_num)⟩) _ 5640482881903601992897005287744548929934140112896 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem node2_0 : jt (1 / 2 ^ 126) 0 10 99 ≤ 1 / 2 ^ 80 :=
  jt_small 0 10 99 80 (by decide) (by decide) (zero80 10 99 (by decide) (by decide))

theorem node2_1 : jt (1 / 2 ^ 126) 5 99 120 ≤ 1 / 2 ^ 51 :=
  jt_small 5 99 120 51 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 5 99 119 26770 2786 77 51 (by decide +kernel))

theorem node2_2 : jt (1 / 2 ^ 126) 5 120 216 ≤ 1 / 2 ^ 51 :=
  jt_small 5 120 216 51 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 5 120 215 32834 3057 81 51 (by decide +kernel))

theorem node2_3 : jt (1 / 2 ^ 126) 6 216 450 ≤ 1 / 2 ^ 51 :=
  jt_small 6 216 450 51 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 6 216 449 27292 3167 77 51 (by decide +kernel))

theorem node2_4 : jt (1 / 2 ^ 126) 7 450 1193 ≤ 1 / 2 ^ 51 :=
  jt_small 7 450 1193 51 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 7 450 1192 25578 3391 76 51 (by decide +kernel))

theorem node2_5 : jt (1 / 2 ^ 126) 9 1193 2294 ≤ 1 / 2 ^ 51 :=
  jt_small 9 1193 2294 51 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 9 1193 2293 13534 3469 67 51 (by decide +kernel))

theorem node2_6 : jt (1 / 2 ^ 126) 9 2294 9318 ≤ 1 / 2 ^ 51 :=
  jt_small 9 2294 9318 51 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 9 2294 9317 26191 3767 73 51 (by decide +kernel))

theorem node2_7 : jt (1 / 2 ^ 126) 6 9318 1328199 ≤ 1 / 2 ^ 51 :=
  jt_small 6 9318 1328199 51 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 6 9318 1328198 1220174 4076 656 51 ShrincsGolfCandidate.Match.Num.large9318)

theorem err2 : errF (1 / 2 ^ 126) (tr 2) ≤ (shortage 2 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(0, 10, 99, 1329227995784915872903807060280344576), (5, 99, 120, 713623846352979940529142984724747568191373312), (5, 120, 216, 713623846352979940529142984724747568191373312), (6, 216, 450, 713623846352979940529142984724747568191373312), (7, 450, 1193, 713623846352979940529142984724747568191373312), (9, 1193, 2294, 713623846352979940529142984724747568191373312), (9, 2294, 9318, 713623846352979940529142984724747568191373312), (6, 9318, 1328199, 713623846352979940529142984724747568191373312)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node2_0.trans (by norm_num), node2_1.trans (by norm_num), node2_2.trans (by norm_num), node2_3.trans (by norm_num), node2_4.trans (by norm_num), node2_5.trans (by norm_num), node2_6.trans (by norm_num), node2_7.trans (by norm_num)⟩) _ 90630228656969635907670390791730244876188516352 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem err3 : errF (1 / 2 ^ 126) (tr 3) ≤ 1 / 2^132 := by
  refine (errF_le (1 / 2 ^ 126) [(0, 12, 112, 1), (4, 112, 115, 1152921504606846976), (4, 115, 134, 1152921504606846976), (4, 134, 274, 1152921504606846976), (6, 274, 543, 1152921504606846976), (7, 543, 1492, 1152921504606846976), (8, 1492, 7183, 1152921504606846976), (0, 12, 115, 1), (19, 7183, 1, 1152921504606846976)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_z112.trans (by norm_num), s3_6.trans (by norm_num), s3_5.trans (by norm_num), s3_4.trans (by norm_num), s3_3.trans (by norm_num), s3_2.trans (by norm_num), s3_1.trans (by norm_num), s3_z115.trans (by norm_num), s3_0.trans (by norm_num)⟩) _ 117597993469898391655 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem node4_0 : jt (1 / 2 ^ 126) 7 422 1096 ≤ 1 / 2 ^ 32 :=
  jt_small 7 422 1096 32 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 7 422 1095 22517 3442 100 32 (by decide +kernel))

theorem node4_1 : jt (1 / 2 ^ 126) 9 1096 1965 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1096 1965 36 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 9 1096 1964 11943 3500 95 36 (by decide +kernel))

theorem node4_2 : jt (1 / 2 ^ 126) 9 1965 6839 ≤ 1 / 2 ^ 36 :=
  jt_small 9 1965 6839 36 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 9 1965 6838 21526 3759 95 36 (by decide +kernel))

theorem node4_3 : jt (1 / 2 ^ 126) 6 6839 722181 ≤ 1 / 2 ^ 36 :=
  jt_small 6 6839 722181 36 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 6 6839 722180 860932 4070 461 36 ShrincsGolfCandidate.Match.Num.large6839)

theorem err4 : errF (1 / 2 ^ 126) (tr 4) ≤ (shortage 4 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(7, 422, 1096, 374144419156711147060143317175368453031918731001856), (9, 1096, 1965, 23384026197294446691258957323460528314494920687616), (9, 1965, 6839, 23384026197294446691258957323460528314494920687616), (6, 6839, 722181, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node4_0.trans (by norm_num), node4_1.trans (by norm_num), node4_2.trans (by norm_num), node4_3.trans (by norm_num)⟩) _ 3156843536634750303319959238667171322456814292828160 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem node5_0 : jt (1 / 2 ^ 126) 7 422 157 ≤ 1 / 2 ^ 80 :=
  jt_small 7 422 157 80 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 7 422 156 27307 3098 100 80 (by decide +kernel))

theorem node5_1 : jt (1 / 2 ^ 126) 4 157 1096 ≤ 1 / 2 ^ 36 :=
  jt_small 4 157 1096 36 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 4 157 1095 90001 3729 95 36 (by decide +kernel))

theorem err5 : errF (1 / 2 ^ 126) (tr 5) ≤ (shortage 5 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(7, 422, 157, 1329227995784915872903807060280344576), (4, 157, 1096, 23384026197294446691258957323460528314494920687616), (9, 1096, 1965, 23384026197294446691258957323460528314494920687616), (9, 1965, 6839, 23384026197294446691258957323460528314494920687616), (6, 6839, 722181, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node5_0.trans (by norm_num), node5_1.trans (by norm_num), node4_1.trans (by norm_num), node4_2.trans (by norm_num), node4_3.trans (by norm_num)⟩) _ 350760392959437968016816918505874385630388295827456 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem node6_0 : jt (1 / 2 ^ 126) 7 422 76 ≤ 1 / 2 ^ 80 :=
  jt_small 7 422 76 80 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 7 422 75 27307 3098 100 80 (by decide +kernel))

theorem node6_1 : jt (1 / 2 ^ 126) 4 76 157 ≤ 1 / 2 ^ 36 :=
  jt_small 4 76 157 36 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check_sound 4 76 156 40956 3374 95 36 (by decide +kernel))

theorem err6 : errF (1 / 2 ^ 126) (tr 6) ≤ (shortage 6 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(7, 422, 76, 1329227995784915872903807060280344576), (4, 76, 157, 23384026197294446691258957323460528314494920687616), (4, 157, 1096, 23384026197294446691258957323460528314494920687616), (9, 1096, 1965, 23384026197294446691258957323460528314494920687616), (9, 1965, 6839, 23384026197294446691258957323460528314494920687616), (6, 6839, 722181, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node6_0.trans (by norm_num), node6_1.trans (by norm_num), node5_1.trans (by norm_num), node4_1.trans (by norm_num), node4_2.trans (by norm_num), node4_3.trans (by norm_num)⟩) _ 724904812116170382724892794335209299575271512342528 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

#print axioms err1
#print axioms err3
#print axioms err4
end Alias29.Shortage
