import RootEarlyJoint
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {A : Type} [Fintype A]

def uniform (A : Type) [Fintype A] [Nonempty A] : ProbComp A :=
  @uniformSample A (SampleableType.ofFintype A)

theorem uniformMean [Nonempty A] (f : A → ℚ) (hf : ∀ x, 0 ≤ f x) :
    expectedValue (uniform A) (fun x => ENNReal.ofReal (f x : ℝ)) =
      ENNReal.ofReal (umean A f : ℝ) := by
  have hp : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [expectedValue_def,tsum_fintype,umean,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_sum_of_nonneg
      (fun x _ => Rat.cast_nonneg.mpr (hf x)), ENNReal.ofReal_natCast]
  simp only [uniform,@probOutput_uniformSample A (SampleableType.ofFintype A),← mul_sum,
    div_eq_mul_inv,mul_comm]

theorem filterMean [DecidableEq A] (p : A → Prop) [DecidablePred p] (f : A → ℚ) :
    umean ↥(univ.filter p) (fun x => f x.1) =
      umean A (fun x => if p x then f x else 0) /
      umean A (fun x => if p x then 1 else 0) := by
  classical
  unfold umean
  rw [← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Fintype.card_coe]
  rw [sum_coe_sort (univ.filter p) f]
  by_cases h : Fintype.card A = 0
  · have hz : (univ.filter p).card = 0 := Nat.eq_zero_of_le_zero
      ((card_filter_le _ _).trans (by rw [card_univ,h]))
    simp [h,hz]
  · exact (div_div_div_cancel_right₀ (by exact_mod_cast h : (Fintype.card A : ℚ) ≠ 0) _ _).symm

attribute [local irreducible] live weight cls draw
def selected (a : Bad) := univ.filter (fun l : Location => locate l ∈ live a)

theorem liveUnit (a : Bad) :
    umean Location (fun l => if locate l ∈ live a then 1 else 0) = (weight a : ℚ)/Z := by
  simpa only [RootGame.const,mul_one] using liveMean a (fun _ => 1)

theorem weightPos (a : Bad) : 0 < (weight a : ℚ)/Z := by
  have h := (show 0 < Zm by decide +kernel).trans_le (liveMass a).1
  have hZ : 0 < Z := by decide +kernel
  positivity

instance inhabitedSelected (a : Bad) : Nonempty (selected a) := by
  by_contra h
  have hh (l : Location) : locate l ∉ live a :=
    fun e => h ⟨⟨l,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩
  have e := liveUnit a
  simp only [hh,if_false,umean,sum_const_zero,zero_div] at e
  exact (weightPos a).ne e

theorem selectedMean (a : Bad) (f : P → ℚ) :
    umean (selected a) (fun x => f (locate x.1)) = (draw a).ev f := by
  rw [selected,filterMean (fun l : Location => locate l ∈ live a) (fun l => f (locate l)),
    liveMean,liveUnit,mul_div_cancel_left₀ _ (weightPos a).ne']

def digest (a : Bad) : ProbComp (P × Choice) :=
  (fun x : (selected a) × Choice => (locate x.1.val,x.2)) <$> uniform ((selected a) × Choice)

theorem digestMean (a : Bad) (f : P → Choice → ℚ) (hf : ∀ j x, 0 ≤ f j x) :
    expectedValue (digest a) (fun d => ENNReal.ofReal (f d.1 d.2 : ℝ)) =
      ENNReal.ofReal ((draw a).ev (fun j => umean Choice (f j)) : ℝ) := by
  rw [digest,expectedValue_map]
  rw [uniformMean (fun x : (selected a) × Choice => f (locate x.1.val) x.2) (fun _ => hf _ _),
    umean_prod,selectedMean a (fun j => umean Choice (f j))]
#print axioms digestMean
end
end Short2755.Primary.RootGame.Counter92
