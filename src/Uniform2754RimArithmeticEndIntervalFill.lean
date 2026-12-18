import Uniform2754RimArithmeticEndIntervalBridge
import Uniform2754RimArithmeticReducedD2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096

def demand (c h : ℕ) := (c,h) ∈ leftToCheck 34

private theorem size {n c h : ℕ} (x : (c,h) ∈ leftToCheck n) : c+h ≤ n :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp x).1).2.2.2

private theorem subset {c h : ℕ} (x : (c,h) ∈ leftToCheck 28) : (c,h) ∈ leftToCheck 34 := by
  obtain ⟨y,z⟩ := Finset.mem_filter.mp x
  obtain ⟨s,a,b,ab⟩ := Finset.mem_filter.mp y
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨s,a,b,ab.trans (by decide)⟩,z⟩

def agrees (n : ℕ) (out : Values) : Prop :=
  ∀ c h, (c,h) ∈ leftToCheck n →
    (1020*32400^2:ℤ)^(78-34) * out c h = (get (lookup candidate78 c) h : ℤ)

variable {wL wE : ℕ} {L : Cap.Grid} {out : Values}

theorem deployD2 (d : Deployment 34 wL wE demand L out) (check : agrees 28 out)
    (c h : ℕ) (hc : c < 6) (hh : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  refine fillD2 ?_ c h hc hh
  intro i j mem
  have h34 := subset mem
  exact (deploy_scaled d (by decide) i j (size h34) h34).trans (check i j mem)

theorem deployD1 (d : Deployment 34 wL wE demand L out)
    (check : ∀ c h, (c,h) ∈ leftToCheck 34 →
      out c h * (2^128:ℤ) ≤ (get (lookup sparseReceipt c) h : ℤ) * Cap.denominator 34 h) :
    MixedUpper := by
  apply fillD1
  intro i j mem
  have hd : (0:ℚ) < (Cap.denominator 34 j:ℚ) := by unfold Cap.denominator; positivity
  rw [Cap.transfer_eq 34 i j (size mem) (by decide),deployed d (by decide) i j (size mem) mem,
    limit,div_le_div_iff₀ hd (by positivity)]
  exact_mod_cast check i j mem

theorem deployBoth (d : Deployment 34 wL wE demand L out) (check : agrees 34 out) :
    MixedUpper ∧ ∀ c h, c < 6 → c+h ≤ 28 →
      numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  refine ⟨fillD1 ?_, deployD2 d (fun c h mem => check c h (subset mem))⟩
  intro i j mem
  rw [transfer,deploy_scaled d (by decide) i j (size mem) mem,check i j mem,Int.cast_natCast]
  exact candidate78_le i j ((size mem).trans (by decide))

#print axioms deployD1
#print axioms deployBoth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
