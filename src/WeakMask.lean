import WeakTilt
namespace Short2755.Primary.RootGame.CellChoice.Build.Weak
open Windows RateAudit Finset FitsCert Distinct HighTail
open _root_.Short2755.Primary.Grid.Join.Measure
open KeyTail
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

variable (a : Failures)
def branchCut : Finset P := univ ×ˢ a.branch
def suffixCut : Finset P := univ ×ˢ (univ ×ˢ a.suffix)
def topCut : Finset P := univ ×ˢ (univ ×ˢ (univ ×ˢ a.top))
def surviving : Finset P := univ \ (a.leaf ∪ branchCut a ∪ suffixCut a ∪ topCut a)
def mass := bill copies (surviving a)
theorem lower (h : usable a) : Second.Zw ≤ mass a ∧ mass a ≤ Z := by
  have z (s : Finset P) : bill copies s ≤ s.card*36 := by
    exact (sum_le_card_nsmul _ _ 36 (fun p _ => show copies (cls p) ≤ 36 from
      (by decide +kernel : ∀ t, copies t ≤ 36) _)).trans_eq (by rw [smul_eq_mul])
  have u := (z a.leaf).trans (Nat.mul_le_mul_right 36 h.1)
  have v : bill copies (branchCut a) ≤ 512*145*36 := by
    refine (z _).trans (Nat.mul_le_mul_right 36 ?_)
    simpa [branchCut] using Nat.mul_le_mul_left 512 h.2.1
  have w (S : Finset Tail) : bill copies (univ ×ˢ (univ ×ˢ S)) ≤ 512*(Z1*6)*S.card := by
    unfold FitsCert.bill cls
    rw [sum_product]
    simp only [sum_product,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [sum_comm]
    have bound := sum_le_card_nsmul S (fun t => ∑ b : Fin 992, copies (kind b t.2)) (Z1*6)
      (fun t _ => by rw [fan]; split <;> decide +kernel)
    rw [smul_eq_mul] at bound
    exact (Nat.mul_le_mul_left 512 bound).trans_eq (by ring)
  have s : bill copies (suffixCut a) ≤ 512*(Z1*6)*12 :=
    (w a.suffix).trans (Nat.mul_le_mul_left _ h.2.2.1)
  have t : bill copies (topCut a) ≤ 512*(Z1*6)*(512*5) := by
    apply (w (univ ×ˢ a.top)).trans
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.2.2.2)
  have both := (FitsCert.union copies (a.leaf ∪ branchCut a) (suffixCut a)).trans
    (Nat.add_le_add ((FitsCert.union copies a.leaf (branchCut a)).trans (Nat.add_le_add u v)) s)
  have all := (FitsCert.union copies (a.leaf ∪ branchCut a ∪ suffixCut a) (topCut a)).trans
    (Nat.add_le_add both t)
  have b := (sum_sdiff (f:=fun p => copies (cls p))
      (subset_univ (a.leaf ∪ branchCut a ∪ suffixCut a ∪ topCut a))).symm.le.trans
    (Nat.add_le_add_left all _)
  change bill copies univ ≤ mass a + _ at b
  rw [massFull] at b
  have eq : Z = Second.Zw + (614407*36 + 512*145*36 + 512*(Z1*6)*12 + 512*(Z1*6)*(512*5)) :=
    by decide +kernel
  constructor
  · omega
  · rw [←massFull]
    exact sum_le_sum_of_subset (subset_univ _)

def clean : Bad := ⟨∅,∅,∅,by decide,by decide,by decide⟩
theorem cleanLive : live clean = univ := by simp [live,clean,firstCut,secondCut]
theorem cleanWt (j : P) : (draw clean).wt j = rate Z (cls j) := by
  have e : weight clean = Z := by rw [weight,cleanLive,massFull]
  exact (if_pos (by rw [cleanLive]; exact mem_univ j : j ∈ live clean)).trans (congrArg (fun w : ℕ => rate w (cls j)) e)

def masked (h : usable a) : Law P where
  wt p := if p ∈ surviving a then rate (mass a) (cls p) else 0
  pos p := by unfold rate; split <;> positivity
  unit := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    unfold rate
    rw [←sum_div,←Nat.cast_sum]
    change (mass a:ℚ) / mass a = 1
    have e : 0 < mass a := lt_of_lt_of_le (by decide +kernel : 0 < Second.Zw) (lower a h).1
    exact div_self (by positivity)
#print axioms lower
#print axioms cleanWt
end
end Short2755.Primary.RootGame.CellChoice.Build.Weak
-- probe orig032 1231
