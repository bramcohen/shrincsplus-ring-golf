import Uniform2754FinalPEvent
import Uniform2754FinalPDraw
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct
variable (P : _root_.Alias29.U2754.DigestP.Point) (a : SetData)
  (t : _root_.Alias29.U2754.DigestP.Carry P)

def live := univ.filter (fun x => good P a t x = true)
theorem exists_live : Nonempty (live P a t) := by
  by_contra h
  have z (d : Answer) : ¬good P a t d = true :=
    fun e => h ⟨⟨d,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩
  have u := freq_pos P a
  rw [←freq_eq P a t] at u
  simp [z,umean] at u

def pass := good P a t <$> Counter92.uniform Answer
def dist : ProbComp Answer :=
  letI := exists_live P a t
  Subtype.val <$> Counter92.uniform (live P a t)

theorem law_draw (f : Place → Ticket → ℚ) (hf : ∀ j x, 0 ≤ f j x) :
    expectedValue (dist P a t) (fun d =>
      ENNReal.ofReal (f (Draw2754P.read P d).1 (Draw2754P.read P d).2 : ℝ)) =
      ENNReal.ofReal (visit a f : ℝ) := by
  let := exists_live P a t
  rw [dist,expectedValue_map,uniformMean
    (fun x : live P a t => f (Draw2754P.read P x.val).1 (Draw2754P.read P x.val).2) (fun _ => hf _ _)]
  rw [live,filterMean (fun d => good P a t d = true)
      (fun d => f (Draw2754P.read P d).1 (Draw2754P.read P d).2),
    draw,freq_eq,mul_div_cancel_left₀ _ (freq_pos P a).ne']
theorem pass_prob : chance (pass P a t) (· = true) = freq P a := by
  obtain ⟨l,_,e⟩ := chance_ok (pass P a t) (· = true)
  apply Rat.cast_injective (α:=ℝ)
  apply (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr l) (Rat.cast_nonneg.mpr (freq_pos P a).le)).mp
  rw [e,pass,expectedValue_map,←freq_eq P a t,←uniformMean _ (fun _ => by split <;> norm_num)]
  apply congrArg (expectedValue _)
  funext x
  cases e : good P a t x <;> simp [ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind]
#print axioms law_draw
#print axioms pass_prob
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
