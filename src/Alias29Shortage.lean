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

private abbrev J (b m n e : ℕ) := jt (1 / 2 ^ 126) b m n ≤ 1 / 2 ^ e
private theorem js (b m T e a1 a2 a3 : ℕ)
    (hc : ShrincsGolfCandidate.Match.Num.check b m T a1 a2 a3 e = true := by decide +kernel)
    (hm : m ≤ 16000 := by decide) (he : e ≤ 80 := by decide) : J b m (T + 1) e :=
  jt_small b m (T + 1) e hm he (ShrincsGolfCandidate.Match.Num.check_sound b m T a1 a2 a3 e hc)
private theorem jz (m n : ℕ)
    (hm : m ≤ 16000 := by decide) (hn : n ≤ m * m := by decide) : J 0 m n 80 :=
  jt_small 0 m n 80 hm (by decide) (zero80 m n hm hn)
private theorem jb (b m T e a1 a2 a3 b1 b2 b3 : ℕ)
    (h1 : ShrincsGolfCandidate.Match.Num.check b m T a1 a2 a3 e = true := by decide +kernel)
    (h2 : ShrincsGolfCandidate.Match.Num.check b (m - 2) T b1 b2 b3 100 = true := by decide +kernel)
    (hm : m ≤ 16000 := by decide) (he : e ≤ 176 := by decide) : J b m (T + 1) e :=
  jt_big b m (T + 1) e hm he (ShrincsGolfCandidate.Match.Num.check_sound b m T a1 a2 a3 e h1)
    (ShrincsGolfCandidate.Match.Num.check_sound b (m - 2) T b1 b2 b3 100 h2)

theorem s3_0 : jt (1 / 2 ^ 126) 19 7183 1 ≤ 1 / 2 ^ 140 :=
  jt_big 19 7183 1 140 (by norm_num) (by norm_num) (ckRoot_sound 19 7183 18195737869231482528 140 (by decide +kernel))
    (ckRoot_sound 19 7181 18195807280661565945 100 (by decide +kernel))
theorem s3_1 : J 8 1492 7183 140 := jb 8 1492 7182 140 44451 3642 52 44220 3645 52
theorem s3_2 : J 7 543 1492 140 := jb 7 543 1491 140 35657 3319 47 35387 3323 47
theorem s3_3 : J 6 274 543 140 := jb 6 274 542 140 38640 3129 49 38261 3131 49
theorem s3_4 : J 4 134 274 140 := jb 4 134 273 140 78615 3381 71 77554 3378 70
theorem s3_5 : J 4 115 134 140 := jb 4 115 133 140 65591 3172 64 64557 3166 63
theorem s3_6 : J 4 112 115 140 := jb 4 112 114 140 63478 3123 62 62446 3117 62
theorem s3_z112 : jt (1 / 2 ^ 126) 0 12 112 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 112 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem s3_z115 : jt (1 / 2 ^ 126) 0 12 115 ≤ 1 / 2 ^ 200 := jt_zero _ (by positivity) le_rfl 12 115 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem node0_0 : J 0 10 92 80 := jz 10 92

theorem node0_1 : J 5 92 112 40 := js 5 92 111 40 24322 2777 75

theorem node0_2 : J 5 112 201 40 := js 5 112 200 40 29900 3051 79

theorem node0_3 : J 6 201 404 40 := js 6 201 403 40 24521 3164 75

theorem node0_4 : J 7 404 966 40 := js 7 404 965 40 22099 3366 73

theorem node0_5 : J 9 966 1473 40 := js 9 966 1472 40 10611 3392 66

theorem node0_6 : J 8 1473 7668 40 := js 8 1473 7667 40 36391 3782 78

theorem node0_7 : J 6 7668 898520 40 := js 6 7668 898519 40 977693 4072 538 ShrincsGolfCandidate.Match.Num.large7668

theorem err0 : errF (1 / 2 ^ 126) (tr 0) ≤ (shortage 0 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(0, 10, 92, 2^120), (5, 92, 112, 2^160), (5, 112, 201, 2^160), (6, 201, 404, 2^160), (7, 404, 966, 2^160), (9, 966, 1473, 2^160), (8, 1473, 7668, 2^160), (6, 7668, 898520, 2^160)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node0_0.trans (by norm_num), node0_1.trans (by norm_num), node0_2.trans (by norm_num), node0_3.trans (by norm_num), node0_4.trans (by norm_num), node0_5.trans (by norm_num), node0_6.trans (by norm_num), node0_7.trans (by norm_num)⟩) _ 185610707941194811795328442986699630800019317063680 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem node1_0 : J 0 9 63 80 := jz 9 63

theorem node1_1 : J 4 63 72 46 := js 4 63 71 46 35399 2838 83

theorem node1_2 : J 4 72 116 46 := js 4 72 115 46 41015 3047 87

theorem node1_3 : J 5 116 206 46 := js 5 116 205 46 31467 3042 80

theorem node1_4 : J 6 206 413 46 := js 6 206 412 46 25808 3150 95

theorem node1_5 : J 7 413 990 46 := js 7 413 989 46 23254 3346 95

theorem node1_6 : J 9 990 1534 46 := js 9 990 1533 46 11093 3374 95

theorem node1_7 : J 8 1534 8298 46 := js 8 1534 8297 46 38675 3782 95

theorem node1_8 : J 0 9 72 80 := jz 9 72

theorem node1_9 : J 6 8298 1064219 46 := js 6 8298 1064218 46 1063745 4074 560 ShrincsGolfCandidate.Match.Num.large8298

theorem err1 : errF (1 / 2 ^ 126) (tr 1) ≤ (shortage 1 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(0, 9, 63, 2^120), (4, 63, 72, 2^154), (4, 72, 116, 2^154), (5, 116, 206, 2^154), (6, 206, 413, 2^154), (7, 413, 990, 2^154), (9, 990, 1534, 2^154), (8, 1534, 8298, 2^154), (0, 9, 72, 2^120), (6, 8298, 1064219, 2^154)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node1_0.trans (by norm_num), node1_1.trans (by norm_num), node1_2.trans (by norm_num), node1_3.trans (by norm_num), node1_4.trans (by norm_num), node1_5.trans (by norm_num), node1_6.trans (by norm_num), node1_7.trans (by norm_num), node1_8.trans (by norm_num), node1_9.trans (by norm_num)⟩) _ 5640482881903601992897005287744548929934140112896 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem node2_0 : J 0 10 99 80 := jz 10 99

theorem node2_1 : J 5 99 120 51 := js 5 99 119 51 26770 2786 77

theorem node2_2 : J 5 120 216 51 := js 5 120 215 51 32834 3057 81

theorem node2_3 : J 6 216 450 51 := js 6 216 449 51 27292 3167 77

theorem node2_4 : J 7 450 1193 51 := js 7 450 1192 51 25578 3391 76

theorem node2_5 : J 9 1193 2294 51 := js 9 1193 2293 51 13534 3469 67

theorem node2_6 : J 9 2294 9318 51 := js 9 2294 9317 51 26191 3767 73

theorem node2_7 : J 6 9318 1328199 51 := js 6 9318 1328198 51 1220174 4076 656 ShrincsGolfCandidate.Match.Num.large9318

theorem err2 : errF (1 / 2 ^ 126) (tr 2) ≤ (shortage 2 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(0, 10, 99, 2^120), (5, 99, 120, 2^149), (5, 120, 216, 2^149), (6, 216, 450, 2^149), (7, 450, 1193, 2^149), (9, 1193, 2294, 2^149), (9, 2294, 9318, 2^149), (6, 9318, 1328199, 2^149)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node2_0.trans (by norm_num), node2_1.trans (by norm_num), node2_2.trans (by norm_num), node2_3.trans (by norm_num), node2_4.trans (by norm_num), node2_5.trans (by norm_num), node2_6.trans (by norm_num), node2_7.trans (by norm_num)⟩) _ 90630228656969635907670390791730244876188516352 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem err3 : errF (1 / 2 ^ 126) (tr 3) ≤ 1 / 2^132 := by
  refine (errF_le (1 / 2 ^ 126) [(0, 12, 112, 1), (4, 112, 115, 2^60), (4, 115, 134, 2^60), (4, 134, 274, 2^60), (6, 274, 543, 2^60), (7, 543, 1492, 2^60), (8, 1492, 7183, 2^60), (0, 12, 115, 1), (19, 7183, 1, 2^60)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨s3_z112.trans (by norm_num), s3_6.trans (by norm_num), s3_5.trans (by norm_num), s3_4.trans (by norm_num), s3_3.trans (by norm_num), s3_2.trans (by norm_num), s3_1.trans (by norm_num), s3_z115.trans (by norm_num), s3_0.trans (by norm_num)⟩) _ 117597993469898391655 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem node4_0 : J 7 422 1096 32 := js 7 422 1095 32 22517 3442 100

theorem node4_1 : J 9 1096 1965 36 := js 9 1096 1964 36 11943 3500 95

theorem node4_2 : J 9 1965 6839 36 := js 9 1965 6838 36 21526 3759 95

theorem node4_3 : J 6 6839 722181 36 := js 6 6839 722180 36 860932 4070 461 ShrincsGolfCandidate.Match.Num.large6839

theorem err4 : errF (1 / 2 ^ 126) (tr 4) ≤ (shortage 4 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(7, 422, 1096, 2^168), (9, 1096, 1965, 2^164), (9, 1965, 6839, 2^164), (6, 6839, 722181, 2^164)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node4_0.trans (by norm_num), node4_1.trans (by norm_num), node4_2.trans (by norm_num), node4_3.trans (by norm_num)⟩) _ 3156843536634750303319959238667171322456814292828160 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem node5_0 : J 7 422 157 80 := js 7 422 156 80 27307 3098 100

theorem node5_1 : J 4 157 1096 36 := js 4 157 1095 36 90001 3729 95

theorem err5 : errF (1 / 2 ^ 126) (tr 5) ≤ (shortage 5 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(7, 422, 157, 2^120), (4, 157, 1096, 2^164), (9, 1096, 1965, 2^164), (9, 1965, 6839, 2^164), (6, 6839, 722181, 2^164)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node5_0.trans (by norm_num), node5_1.trans (by norm_num), node4_1.trans (by norm_num), node4_2.trans (by norm_num), node4_3.trans (by norm_num)⟩) _ 350760392959437968016816918505874385630388295827456 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

theorem node6_0 : J 7 422 76 80 := js 7 422 75 80 27307 3098 100

theorem node6_1 : J 4 76 157 36 := js 4 76 156 36 40956 3374 95

theorem err6 : errF (1 / 2 ^ 126) (tr 6) ≤ (shortage 6 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(7, 422, 76, 2^120), (4, 76, 157, 2^164), (4, 157, 1096, 2^164), (9, 1096, 1965, 2^164), (9, 1965, 6839, 2^164), (6, 6839, 722181, 2^164)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node6_0.trans (by norm_num), node6_1.trans (by norm_num), node5_1.trans (by norm_num), node4_1.trans (by norm_num), node4_2.trans (by norm_num), node4_3.trans (by norm_num)⟩) _ 724904812116170382724892794335209299575271512342528 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

end Alias29.Shortage
