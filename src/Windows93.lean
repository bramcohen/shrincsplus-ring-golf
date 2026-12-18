import Short2755
-- #850 J9 arithmetic for the 93-bit candidate. The inner bounds remain hypotheses.
namespace Short2755.Windows
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 100000
def LD : Nat := 2^40 + 2^31 + 2^20
def Zm : Nat := Z - (36*614407 + 512*36*82 + 512*Z1*6*2)
def hb : ℚ := (npos 2 * 128 : Nat) * ((LD*36 : Nat)/(Zm*1024 : ℚ))^8 + 1/2^19
def halfRate : ℚ := c*(hb/2 + 1/2^40) + 1/2^24*(3/2*c)
def tier : ℚ := 1 + 5*(1/2^24)
def residual : ℚ := 3*(1/2^160) + 1/2^366 + 33/10/2^130
def floorQ : ℚ := 1/2^128
def saltRate : ℚ := 1/2^92
def l6 (y : ℚ) : ℚ := (1+y+y^2/2+y^3/6+y^4/24+y^5/120+y^6*7/(720*6))⁻¹
structure Row where
  lo : Nat
  hi : Nat
  cap : Nat
  k : Nat
  excess : ℚ
  theta : ℚ
  second : ℚ
def hazard (w : Row) := c + w.excess - floorQ
def y (w : Row) := w.lo * hazard w * (1 + 2 * hazard w)
def tape (w : Row) := floorQ + (1-l6 (y w))/w.lo
def early (w : Row) := w.theta * (saltRate + w.hi * saltRate^2) +
    (w.second / w.theta + 1/2^367) / w.lo
def bill (w : Row) := (1+1/2^80 : ℚ) *
    (tier * (tape w + early w) + halfRate + residual / w.lo) + floorQ / w.lo
def Checks (w : Row) : Prop :=
  0 < w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ 2^127 ∧ 0 ≤ hazard w ∧ hazard w ≤ 1/2 ∧
  y w ≤ 1 ∧ 0 < w.theta ∧ (w.hi*saltRate)*(1/2^w.k) -
  ((w.cap+1 : Nat) : ℚ)*((1/2^w.k)/(1+1/2^w.k)) ≤ -255 ∧
  3*c ≤ 5*tape w ∧ bill w ≤ 1/2^127
def G : Row := ⟨761376,2030738984965797987745792,1024,1,
    (51295010423 / 170141183460469231731687303715884105728000000000000) / 4, 8 * (961548 / 2 ^ 68), 32 * (123/100/2^168)⟩
theorem checkG : Checks G := by unfold Checks; decide +kernel
def H : Row := ⟨2030738984965797987745792,1511677975592091435192798707978338304,611382492,11,
    (51729734377 / 170141183460469231731687303715884105728000000000000) / 4, 8 * (808563 / 2 ^ 113), 32 * (123/100/2^168)⟩
theorem checkH : Checks H := by unfold Checks; decide +kernel
def I : Row := ⟨1511677975592091435192798707978338304,5087714488481062567801685307207712768,2056437386,11,
    (52790080741 / 170141183460469231731687303715884105728000000000000) / 4, 8 * (571740 / 2 ^ 133), 32 * (126/100/2^168)⟩
theorem checkI : Checks I := by unfold Checks; decide +kernel
def J : Row := ⟨5087714488481062567801685307207712768,13199888099348824952698892799547801600,5333738689,12,
    (55370554949 / 170141183460469231731687303715884105728000000000000) / 4, 8 * (808563 / 2 ^ 135), 32 * (131/100/2^168)⟩
theorem checkJ : Checks J := by unfold Checks; decide +kernel
def K : Row := ⟨13199888099348824952698892799547801600,30068153070658544854658775960940183552,12148001999,13,
    (15390719931 / 42535295865117307932921825928971026432000000000000) / 4, 8 * (679917 / 2 ^ 136), 32 * (144/100/2^168)⟩
theorem checkK : Checks K := by unfold Checks; decide +kernel
def L : Row := ⟨30068153070658544854658775960940183552,57591457513974214779578659706083737600,23265933138,13,
    (74328235761 / 170141183460469231731687303715884105728000000000000) / 4, 8 * (679917 / 2 ^ 137), 32 * (170/100/2^168)⟩
theorem checkL : Checks L := by unfold Checks; decide +kernel
def M : Row := ⟨57591457513974214779578659706083737600,96861166418395742211015494077505339392,39128479546,14,
    (99285939033 / 170141183460469231731687303715884105728000000000000) / 4, 8 * (881744 / 2 ^ 138), 32 * (229/100/2^168)⟩
theorem checkM : Checks M := by unfold Checks; decide +kernel
def N : Row := ⟨96861166418395742211015494077505339392,136986659852075111727360397556559380480,55336026449,14,
    (67416515467 / 85070591730234615865843651857942052864000000000000) / 4, 8 * (741455 / 2 ^ 138), 32 * (340/100/2^168)⟩
theorem checkN : Checks N := by unfold Checks; decide +kernel
def O : Row := ⟨136986659852075111727360397556559380480,170141183460469231731687303715884105728,71761947897,5,
    (2870874853 / 2658455991569831745807614120560689152000000000000) / 4, 8 * (679917 / 2 ^ 138), 32 * (576/100/2^168)⟩
theorem checkO : Checks O := by unfold Checks; decide +kernel
def table : List Row := [G, H, I, J, K, L, M, N, O]
theorem allChecked (w : Row) (h : w ∈ table) : Checks w := by
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkG
  · exact checkH
  · exact checkI
  · exact checkJ
  · exact checkK
  · exact checkL
  · exact checkM
  · exact checkN
  · exact checkO
theorem covered (q : Nat) (low : 761376 ≤ q) (high : q ≤ 2^127) :
    ∃ w ∈ table, w.lo ≤ q ∧ q ≤ w.hi := by
  by_cases hG : q ≤ G.hi
  · refine ⟨G, by simp [table], ?_, hG⟩
    simp only [G, H, I, J, K, L, M, N, O] at *
    omega
  by_cases hH : q ≤ H.hi
  · refine ⟨H, by simp [table], ?_, hH⟩
    simp only [G, H, I, J, K, L, M, N, O] at *
    omega
  by_cases hI : q ≤ I.hi
  · refine ⟨I, by simp [table], ?_, hI⟩
    simp only [G, H, I, J, K, L, M, N, O] at *
    omega
  by_cases hJ : q ≤ J.hi
  · refine ⟨J, by simp [table], ?_, hJ⟩
    simp only [G, H, I, J, K, L, M, N, O] at *
    omega
  by_cases hK : q ≤ K.hi
  · refine ⟨K, by simp [table], ?_, hK⟩
    simp only [G, H, I, J, K, L, M, N, O] at *
    omega
  by_cases hL : q ≤ L.hi
  · refine ⟨L, by simp [table], ?_, hL⟩
    simp only [G, H, I, J, K, L, M, N, O] at *
    omega
  by_cases hM : q ≤ M.hi
  · refine ⟨M, by simp [table], ?_, hM⟩
    simp only [G, H, I, J, K, L, M, N, O] at *
    omega
  by_cases hN : q ≤ N.hi
  · refine ⟨N, by simp [table], ?_, hN⟩
    simp only [G, H, I, J, K, L, M, N, O] at *
    omega
  by_cases hO : q ≤ O.hi
  · refine ⟨O, by simp [table], ?_, hO⟩
    simp only [G, H, I, J, K, L, M, N, O] at *
    omega
  simp only [O] at hO
  omega
theorem conditional (q : Nat) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (reduce : ∀ w ∈ table, w.lo ≤ q → q ≤ w.hi → p ≤ q * bill w) :
    p ≤ q / 2^127 := by
  obtain ⟨w, hw, a, b⟩ := covered q low high
  have h := allChecked w hw
  unfold Checks at h
  obtain ⟨_,_,_,_,_,_,_,_,_,close⟩ := h
  exact (reduce w hw a b).trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left close (by positivity))
#print axioms conditional
end Short2755.Windows
