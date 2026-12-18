import Rates
namespace Short2755.Windows
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 100000
set_option linter.unusedSimpArgs false
def tightG : Row := { G with excess := 1351/100000/2^127 }
theorem tightCheckG : Checks tightG := by unfold Checks; decide +kernel
def tightH : Row := { H with excess := 1531/100000/2^127 }
theorem tightCheckH : Checks tightH := by unfold Checks; decide +kernel
def tightI : Row := { I with excess := 1643/100000/2^127 }
theorem tightCheckI : Checks tightI := by unfold Checks; decide +kernel
def tightJ : Row := { J with excess := 1909/100000/2^127 }
theorem tightCheckJ : Checks tightJ := by unfold Checks; decide +kernel
def tightK : Row := { K with excess := 2527/100000/2^127 }
theorem tightCheckK : Checks tightK := by unfold Checks; decide +kernel
def tightL : Row := { L with excess := 3879/100000/2^127 }
theorem tightCheckL : Checks tightL := by unfold Checks; decide +kernel
def tightM : Row := { M with excess := 6309/100000/2^127 }
theorem tightCheckM : Checks tightM := by unfold Checks; decide +kernel
def tightN : Row := { N with excess := 10370/100000/2^127 }
theorem tightCheckN : Checks tightN := by unfold Checks; decide +kernel
def tightO : Row := { O with excess := 15505/100000/2^127 }
theorem tightCheckO : Checks tightO := by unfold Checks; decide +kernel
def tightTable : List Row := [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO]
theorem tightAllChecked (w : Row) (h : w ∈ tightTable) : Checks w := by
  simp only [tightTable, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tightCheckG
  · exact tightCheckH
  · exact tightCheckI
  · exact tightCheckJ
  · exact tightCheckK
  · exact tightCheckL
  · exact tightCheckM
  · exact tightCheckN
  · exact tightCheckO
theorem tightCovered (q : Nat) (low : 761376 ≤ q) (high : q ≤ 2^127) :
    ∃ w ∈ tightTable, w.lo ≤ q ∧ q ≤ w.hi := by
  by_cases hG : q ≤ tightG.hi
  · refine ⟨tightG, by simp [tightTable], ?_, hG⟩
    simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
    omega
  by_cases hH : q ≤ tightH.hi
  · refine ⟨tightH, by simp [tightTable], ?_, hH⟩
    simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
    omega
  by_cases hI : q ≤ tightI.hi
  · refine ⟨tightI, by simp [tightTable], ?_, hI⟩
    simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
    omega
  by_cases hJ : q ≤ tightJ.hi
  · refine ⟨tightJ, by simp [tightTable], ?_, hJ⟩
    simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
    omega
  by_cases hK : q ≤ tightK.hi
  · refine ⟨tightK, by simp [tightTable], ?_, hK⟩
    simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
    omega
  by_cases hL : q ≤ tightL.hi
  · refine ⟨tightL, by simp [tightTable], ?_, hL⟩
    simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
    omega
  by_cases hM : q ≤ tightM.hi
  · refine ⟨tightM, by simp [tightTable], ?_, hM⟩
    simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
    omega
  by_cases hN : q ≤ tightN.hi
  · refine ⟨tightN, by simp [tightTable], ?_, hN⟩
    simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
    omega
  by_cases hO : q ≤ tightO.hi
  · refine ⟨tightO, by simp [tightTable], ?_, hO⟩
    simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
    omega
  simp only [tightO,O] at hO
  omega
theorem tightConditional (q : Nat) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (reduce : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi → p ≤ q * bill w) :
    p ≤ q / 2^127 := by
  obtain ⟨w, hw, a, b⟩ := tightCovered q low high
  have h := tightAllChecked w hw
  unfold Checks at h
  obtain ⟨_,_,_,_,_,_,_,_,_,close⟩ := h
  exact (reduce w hw a b).trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left close (by positivity))
theorem tightCompose {w : Row} (hw : w ∈ tightTable) {q : ℕ} (hq : w.lo ≤ q)
    {t e : ℚ} (ht : t ≤ tier*(q*tape w) + 2/2^160)
    (he : e ≤ q*early w) : combined q t e ≤ q * bill w := by
  have hpos : 0 < (w.lo : ℚ) := by exact_mod_cast (tightAllChecked w hw).1
  have hq' : (w.lo : ℚ) ≤ q := by exact_mod_cast hq
  have hr : residual ≤ q * (residual / w.lo) := by
    calc
      _ = (w.lo : ℚ) * (residual / w.lo) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (by unfold residual; positivity)
  have hf : floorQ ≤ q * (floorQ / w.lo) := by
    calc
      _ = (w.lo : ℚ) * (floorQ / w.lo) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (by unfold floorQ; positivity)
  have hh : t + (tier*e + 1/2^160) + (q*halfRate + 1/2^366) + 33/10/2^130 ≤
      q * (tier * (tape w + early w) + halfRate + residual / w.lo) := by
    have ee := mul_le_mul_of_nonneg_left he (show 0 ≤ tier by unfold tier; positivity)
    unfold residual at hr ⊢
    linarith only [ht,ee,hr]
  have h := add_le_add (mul_le_mul_of_nonneg_left hh (show 0 ≤ biasFactor by unfold biasFactor; positivity)) hf
  unfold combined bill biasFactor at *
  linarith only [h]

theorem tightFromRates (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (rates : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi → ∃ t e : ℚ,
      p ≤ combined q t e ∧ t ≤ tier * (q * tape w) + 2/2^160 ∧ e ≤ q * early w) :
    p ≤ q / 2^127 := by
  apply tightConditional q low high
  intro w hw hl hh
  obtain ⟨_, _, hp, ht, he⟩ := rates w hw hl hh
  exact hp.trans (tightCompose hw hl ht he)
#print axioms tightFromRates
end Short2755.Windows
