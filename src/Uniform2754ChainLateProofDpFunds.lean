import Uniform2754ChainLateProofDpPaymentCover

/-! Compose covers for alternatives, allowing a sample to qualify in several ways. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
open scoped Classical
variable {D E I : Type} {R : D → E → Prop} {cost : E → ℚ} {U : Finset D} {w : ℚ}

def Funds (R : D → E → Prop) (cost : E → ℚ) (U : Finset D) (w : ℚ)
    (test : D → Prop) (v : ℚ) := Pays R cost (U.filter test) (w * v)

theorem Funds.add {A B : D → Prop} {a b : ℚ}
    (ha : Funds R cost U w A a) (hb : Funds R cost U w B b) :
    Funds R cost U w (fun d => A d ∨ B d) (a+b) := by
  unfold Funds at *
  rw [mul_add]
  exact ha.add hb (fun d m => by simpa only [mem_filter,←and_or_left] using m)

theorem Funds.sum (S : Finset I) (test : I → D → Prop) (v : I → ℚ)
    (part : ∀ i ∈ S, Funds R cost U w (test i) (v i)) :
    Funds R cost U w (fun d => ∃ i ∈ S, test i d) (∑ i ∈ S, v i) := by
  unfold Funds at *
  rw [mul_sum]
  refine Pays.sum S (fun i => U.filter (test i)) _ ?_ part
  intro d m
  obtain ⟨hd,i,hi,h⟩ := (@mem_filter _ (fun d => ∃ i ∈ S, test i d) (fun _ => Classical.propDecidable _) _ _).mp m
  exact ⟨i,hi,mem_filter.mpr ⟨hd,h⟩⟩

theorem Funds.gate (P : Prop) [Decidable P] (A : D → Prop) (a : ℚ)
    (part : P → Funds R cost U w A a) :
    Funds R cost U w (fun d => P ∧ A d) (if P then a else 0) := by
  by_cases h : P
  · simpa [h] using part h
  · simp [Funds,h]
    exact Pays.empty le_rfl

theorem Funds.finish {A : D → Prop} {a : ℚ} (ha : Funds R cost U w A a)
    (all : ∀ d ∈ U, A d) : Pays R cost U (w * a) :=
  Pays.mono ha (fun d m => mem_filter.mpr ⟨m,all d m⟩) le_rfl

#print axioms Funds.add
#print axioms Funds.sum
#print axioms Funds.gate
#print axioms Funds.finish
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
