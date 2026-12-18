import Alias29ColumnSupply
import Alias29ColumnBlind
namespace Alias29.TableRun
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg] [Finite G] [Finite Msg]
    [Inhabited D] [Inhabited G]
variable (P : Prm G D) (d : ProbComp (Option D))
theorem visibleEV (e : 𝒮[accDist P] = 𝒮[d]) (A : Adv G Msg D) (q L N : ℕ)
    (F : Core G Msg D → ℝ≥0∞) (hF : ∀ c b, F { c with otherBad := b } = F c) :
    (expectedValue (tab (fun (_ : Msg) => P.r0Dist)) fun r =>
      expectedValue (tab (fun _ => d)) fun T => F (erun P r T A q L emptyCore).1) =
    (expectedValue (sampleList P.dist L) fun b =>
      expectedValue (sampleList P.dist N) fun a =>
        expectedValue (run P A q L (initSt b a)) (fun x => F x.core)) := by
  have h := gameEV P d e A q L (fun z => F z.1) (fun c b _ => hF c b)
  have v := ev_congr_S (detGameO_eq_blind P A q L N) (fun z => F z.1)
  simp only [detGameO,expectedValue_bind,expectedValue_pure] at v
  refine h.symm.trans (v.trans ?_)
  simp only [← runO_fst,expectedValue_bind,expectedValue_pure]
#print axioms visibleEV
end
end Alias29.TableRun
