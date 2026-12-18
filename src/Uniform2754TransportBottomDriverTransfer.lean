import Uniform2754TransportBottomDriverAlign
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false

variable {sz : Sizes} {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (x : K × Coord → Label) (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz (K × Coord)) (tp : Coins) (adv : Adversary sz) (pk : PublicKey)

/-- The good branch carries exactly the raw verifier result and original
request history. All deviations in this channel are charged on the public
run, which is never stopped or conditioned on earlier discrepancies. -/
theorem transfer (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (floor : 3 ≤ calls h (pg .keygen sk))
    (low : ∀ m, 1 ≤ calls h (pg .sign (sk,m))) (Q : ℕ)
    (win : let r := execute h tp (count (after pg sk adv) 0) 0
           r.1 = true ∧ r.2 ≤ Q)
    (good : let t := compile pg adv tp pk
            ∀ i : Fin (Q-2), real pg sk h p t i.val = (p.machine t).run x i.val →
              Correct w a u x pg sk h p t (real pg sk h p t i.val)) :
    let t := compile pg adv tp pk
    ((p.machine t).run x (Q-2)).1 = (.done true,(Raw.eval h pg sk t).2.2.reverse) ∨
    ∃ i : Fin (Q-2), Action.Clash w ((p.machine t).action i.val) a u x := by
  intro t
  by_cases eq : real pg sk h p t (Q-2) = (p.machine t).run x (Q-2)
  · left
    rw [← eq]
    exact terminal pg sk h p tp adv pk kg floor low Q win
  · right
    exact w.departed a u x _ _ _ (align w a u x pg sk h p t (Q-2) good) eq

#print axioms transfer
end
end Uniform2754.Compiler
