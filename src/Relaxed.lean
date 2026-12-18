import Second

namespace Short2755.Relaxed
open Windows
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 100000

def relaxedG : Row :=
  { tightG with excess := 1497/100000/2^127, theta := tightG.theta/8, second := tightG.second/32 }

theorem checkG : Checks relaxedG := by unfold Checks; decide +kernel

theorem secondG : relaxedG.second = @Second.m2C Second.dataG := by decide +kernel

theorem momentsG :
    @Second.NW Second.dataG = relaxedG.cap ∧
    @Second.m2X Second.dataG 1 (@Second.xM Second.dataG) ≤ relaxedG.second ∧
    @Second.m2X Second.dataG 2 (@Second.xM Second.dataG) ≤ 5 * relaxedG.second := by
  rw [secondG]
  exact ⟨Second.checkG.1, Second.checkG.2.2.1, Second.checkG.2.2.2.1⟩

def relaxedTable : List Row := relaxedG :: tightTable.tail

theorem allChecked (w : Row) (hw : w ∈ relaxedTable) : Checks w := by
  rcases List.mem_cons.mp hw with rfl | h
  · exact checkG
  · exact tightAllChecked w (List.mem_of_mem_tail h)

theorem covered (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) :
    ∃ w ∈ relaxedTable, w.lo ≤ q ∧ q ≤ w.hi := by
  obtain ⟨w, hw, hl, hh⟩ := tightCovered q low high
  change w ∈ tightG :: tightTable.tail at hw
  rcases List.mem_cons.mp hw with rfl | h
  · exact ⟨relaxedG, List.mem_cons_self, hl, hh⟩
  · exact ⟨w, List.mem_cons_of_mem _ h, hl, hh⟩

theorem conditional (q : Nat) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (reduce : ∀ w ∈ relaxedTable, w.lo ≤ q → q ≤ w.hi → p ≤ q * bill w) :
    p ≤ q / 2^127 := by
  obtain ⟨w, hw, a, b⟩ := covered q low high
  have h := allChecked w hw
  unfold Checks at h
  obtain ⟨_,_,_,_,_,_,_,_,_,close⟩ := h
  exact (reduce w hw a b).trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left close (by positivity))
theorem compose {w : Row} (hw : w ∈ relaxedTable) {q : ℕ} (hq : w.lo ≤ q)
    {t e : ℚ} (ht : t ≤ tier*(q*tape w) + 2/2^160)
    (he : e ≤ q*early w) : combined q t e ≤ q * bill w := by
  have hpos : 0 < (w.lo : ℚ) := by exact_mod_cast (allChecked w hw).1
  have hq' : (w.lo : ℚ) ≤ q := by exact_mod_cast hq
  have hr : Windows.residual ≤ q * (Windows.residual / w.lo) := by
    calc
      _ = (w.lo : ℚ) * (Windows.residual / w.lo) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (by unfold Windows.residual; positivity)
  have hf : floorQ ≤ q * (floorQ / w.lo) := by
    calc
      _ = (w.lo : ℚ) * (floorQ / w.lo) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (by unfold floorQ; positivity)
  have hh : t + (tier*e + 1/2^160) + (q*halfRate + 1/2^366) + 33/10/2^130 ≤
      q * (tier * (tape w + early w) + halfRate + Windows.residual / w.lo) := by
    have ee := mul_le_mul_of_nonneg_left he (show 0 ≤ tier by unfold tier; positivity)
    unfold Windows.residual at hr ⊢
    linarith only [ht,ee,hr]
  have h := add_le_add (mul_le_mul_of_nonneg_left hh (show 0 ≤ biasFactor by unfold biasFactor; positivity)) hf
  unfold combined bill biasFactor at *
  linarith only [h]

theorem fromRates (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (rates : ∀ w ∈ relaxedTable, w.lo ≤ q → q ≤ w.hi → ∃ t e : ℚ,
      p ≤ combined q t e ∧ t ≤ tier * (q * tape w) + 2/2^160 ∧ e ≤ q * early w) :
    p ≤ q / 2^127 := by
  apply conditional q low high
  intro w hw hl hh
  obtain ⟨_, _, hp, ht, he⟩ := rates w hw hl hh
  exact hp.trans (compose hw hl ht he)
#print axioms fromRates
#print axioms momentsG
end Short2755.Relaxed
