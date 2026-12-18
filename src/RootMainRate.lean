import RootEarlyExperiment
namespace Short2755.Primary.RootGame.Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def tailWeight (x : ℚ) (q : ℕ) := ENNReal.ofReal (((1-x)^q : ℚ) : ℝ)
def hitWeight (x : ℚ) (q : ℕ) := ENNReal.ofReal ((1-(1-x)^q : ℚ) : ℝ)

variable {x : ℚ} (lo : 0 ≤ x) (hi : x ≤ 1)
include lo hi in
theorem weights (q : ℕ) :
    hitWeight x q + tailWeight x q = 1 ∧
    hitWeight x q + tailWeight x q * ENNReal.ofReal (x:ℝ) = hitWeight x (q+1) := by
  have p : (0:ℝ) ≤ ((1-x:ℚ):ℝ) := Rat.cast_nonneg.mpr (by linarith)
  have b : (0:ℝ) ≤ ((1-(1-x)^q:ℚ):ℝ) := Rat.cast_nonneg.mpr
    (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
  have n : (0:ℝ) ≤ (((1-x)^q:ℚ):ℝ) := Rat.cast_nonneg.mpr (pow_nonneg (by linarith) _)
  unfold hitWeight tailWeight
  constructor
  · rw [←ENNReal.ofReal_add b n]
    push_cast
    simp
  · rw [←ENNReal.ofReal_mul n,←ENNReal.ofReal_add b (mul_nonneg n (Rat.cast_nonneg.mpr lo))]
    apply congrArg
    push_cast
    ring

include lo hi in
theorem propagate {A : Type} (dist : ProbComp A) (p f : A → ℝ≥0∞) (q : ℕ)
    (pay : expectedValue dist p ≤ ENNReal.ofReal (x:ℝ))
    (step : ∀ t, f t ≤ hitWeight x q + tailWeight x q * p t) :
    expectedValue dist f ≤ hitWeight x (q+1) := by
  apply (expectedValue_mono dist step).trans
  rw [expectedValue_add,ev_const,ev_const_mul,←(weights lo hi q).2]
  exact add_le_add le_rfl (mul_le_mul' le_rfl pay)

variable {G Msg D : Type} (covered : List D → D → Prop) (C : List D)

def seenMain (s : St G Msg D) := s.core.otherBad = true ∨
  ∃ j ∈ s.core.tag3, covered C j.2.2

theorem seenMainPay (s : St G Msg D) (h : seenMain covered C s) :
    1 ≤ phi covered C s.core := by
  unfold phi
  rcases h with e|⟨j,hj,v⟩
  · rw [ind_of e]; exact le_self_add
  · exact (one_le_sum_of_mem' (f := fun x : G × Msg × D => ind (covered C x.2.2))
      hj (by rw [ind_of v])).trans le_add_self

theorem unseen (s : St G Msg D) (h : ¬seenMain covered C s) :
    phi covered C s.core = 0 := by
  unfold phi
  rw [ind_of_not (fun e => h (.inl e)),zero_add]
  have allZero : ∀ j ∈ s.core.tag3, ind (covered C j.2.2) = 0 :=
    fun j hj => ind_of_not (fun g => h (.inr ⟨j,hj,g⟩))
  exact List.sum_eq_zero fun y hy => by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact allZero j hj
#print axioms propagate
#print axioms unseen
end
end Short2755.Primary.RootGame.Counter92
