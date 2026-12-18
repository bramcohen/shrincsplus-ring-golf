import Alias29ColumnHiddenCond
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
theorem countedEV (e : 𝒮[accDist P] = 𝒮[d]) (A : Adv G Msg D) (q L N : ℕ)
    (F : Core G Msg D × ℕ → ℝ≥0∞) (hF : ∀ c b n, F ({ c with otherBad := b },n) = F (c,n)) :
    (expectedValue (tab (fun (_ : Msg) => P.r0Dist)) fun r =>
      expectedValue (tab (fun _ => d)) fun T => F (erun P r T A q L emptyCore)) =
    (expectedValue (sampleList P.dist L) fun b =>
      expectedValue (sampleList P.dist N) fun a =>
        expectedValue (runO P A q L (initSt b a)) (fun x => F (x.1.core,x.2))) := by
  have h := gameEV P d e A q L F hF
  have v := ev_congr_S (detGameO_eq_blind P A q L N) F
  simp only [detGameO,expectedValue_bind,expectedValue_pure] at v
  exact h.symm.trans v

open scoped Classical in
theorem count_reduce (A : Adv G Msg D) (q L : ℕ) (u : St G Msg D)
    (f : St G Msg D → ℕ → ℝ≥0∞) (small : ∀ x y, f x y ≤ 1)
    (win : St G Msg D → Prop) :
    expectedValue (runO P A q L u) (fun x => if win x.1 then 1 else f x.1 x.2) =
    expectedValue (run P A q L u) (fun x => if win x then 1 else compress (runO P A q L u) f x) := by
  rw [compress_ev _ _ small,←runO_fst]
  simp only [expectedValue_bind,expectedValue_pure]
#print axioms count_reduce
#print axioms countedEV
end
end Alias29.TableRun
