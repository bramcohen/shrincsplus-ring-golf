import HighMix
import HighStream
namespace Short2755.Primary.RootGame.HighTail
open Windows Distinct CountCert Finset FitsCert RateAudit ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 13000
set_option exponentiation.threshold 10000
variable {I : Type} [Fintype I] (a : Bad) (g : P → List Choice → ℚ)
    (stream : P → I → List Choice)

def weighted (i : I) := (draw a).ev (fun p => g p (stream p i))

theorem folded (r : Row) (hr : r ∈ tightTable) (μ : Law I)
    (h : ∀ p, μ.ev (fun i => g p (stream p i)) =
      single ((draw a).wt p) (fun n => hits (g p) n []) (2^40+r.cap) 0)
    (payload : ∀ p ∈ live a, ∀ n, hits (g p) n [] ≤ bound (cls p) n) :
    μ.ev (weighted a g stream) ≤ Cap.U r := by
  have hl : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
  have hu : (weight a:ℚ) ≤ Z := by exact_mod_cast (liveMass a).2
  refine le_trans ?_ (combined r hr a)
  unfold weighted mix
  rw [Law.ev, Law.ev]
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  have e : (∑ i, μ.wt i * ((draw a).wt p * g p (stream p i))) =
      (draw a).wt p * μ.ev (fun i => g p (stream p i)) := by
    rw [Law.ev,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  rw [e,h]
  by_cases mem : p ∈ live a
  · have e' : (draw a).wt p = rate (weight a) (cls p) := if_pos mem
    rw [e']
    have safe := (control hl hu (cls p)).1
    exact mul_le_mul_of_nonneg_left (monotone safe.lo (safe.hi.trans (by norm_num))
      (payload p mem) _ _) safe.lo
  · have z : (draw a).wt p = 0 := if_neg mem
    rw [z,zero_mul,zero_mul]
#print axioms folded
end
end Short2755.Primary.RootGame.HighTail
