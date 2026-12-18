import Uniform2754ChainRepairOuterDot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Grouped
variable {j : ℕ} {I : Type} (S : Finset I) (L : I → Instance n j)

theorem cover (i : Fin 63) (k : Fin 3) {c : ℚ} (hc : 1 ≤ c) (p : ℕ)
    (windows : ∀ t∈S,p ≤ need n (j+12) (L t).d.w.depth (L t).d.w.width)
    (represented : ∀ x b,lengthEvent j i k n b x → ∃ t∈S,1 ≤ (L t).mult ∧ (L t).d.beginAt x b) :
    c^p * occurrenceCost (lengthEvent j i) k n ≤ Load.unitCap k * value S L c := by
  have swap {A : Type} [Fintype A] (f : I → A → ℚ) :
      avg (fun x => ∑ i∈S,f i x)=∑ i∈S,avg (f i) := by unfold avg;rw [sum_comm,sum_div]
  have h : avg (fun x => probability (fun b : Bucket n => lengthEvent j i k n b x)) ≤
      ∑ t∈S,(L t).mult*avg (fun x => probability ((L t).d.beginAt x)) := by
    simp_rw [←avgTimes, ←swap]
    apply avgMono
    intro x
    unfold probability
    simp_rw [←avgTimes, ←swap]
    apply avgMono
    intro b
    have nn (t : I) (_ : t∈S) : 0 ≤ (L t).mult * Masks.ind ((L t).d.beginAt x b) :=
      mul_nonneg (L t).nn (by unfold Masks.ind;split <;> norm_num)
    by_cases he : lengthEvent j i k n b x
    · obtain ⟨t,m,hv,hb⟩ := represented x b he
      exact le_trans (by simpa [Masks.ind,he,hb] using hv) (single_le_sum nn m)
    simpa [Masks.ind,he] using sum_nonneg nn
  rw [targetCost,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c^p)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [mul_left_comm]
  unfold Plan.weight
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc (windows t ht)) ?_) (L t).nn
  unfold avg
  exact div_nonneg (sum_nonneg fun _ _ => probNN _) (by positivity)

theorem pieceCover (i : Fin 63) (k : Fin 3) {c : ℚ} (hc : 1 ≤ c) (p : ℕ)
    (windows : ∀ t∈S,p ≤ need n (j+12) (L t).d.w.depth (L t).d.w.width)
    (represented : ∀ x b,∀ y∈starts i, piece j i k x y b →
        ∃ t∈S,1 ≤ (L t).mult ∧ (L t).d.beginAt x b) :
    c^p * occurrenceCost (lengthEvent j i) k n ≤ Load.unitCap k * value S L c := by
  apply cover S L i k hc p windows
  intro x b h
  obtain ⟨y,g,u⟩ := pieces j i k x b h
  exact represented x b y g u
#print axioms pieceCover
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

