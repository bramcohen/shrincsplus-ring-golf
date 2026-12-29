import Uniform2752ReaderShortBudget
import Uniform2752ReaderForward
import Uniform2752ReaderQuotes

/-! Supply WalkTest from a typed quote, ordered linked reads,
the five path charges and observation of a target. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2754.Digest (Answer)
open ReaderService Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
open Finset
namespace PhysicalTag
variable {sz : ShrincsGolf.Sizes} {K : Type} {q : ℕ}
    (a : PhysicalTag sz K) (pg : Programs sz) (adv : ShrincsGolf.Adversary sz)
    (g : Game Answer) (u : ReaderAtom q)
    (c : Proposal (enlarged sz) K)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (First J)

theorem of_ordered (η : Prop) (T : ℚ) (ok : Priced c)
    (step : ℕ → ℕ)
    (ordered : Forward.Ordered (a.usesAt pg adv g u (seedBid c)) (q-4) step)
    (price : T ≤ pathFee (a.shortViews pg adv g u) (a.offerAt pg adv g u (seedBid c)))
    (event : η → signal g ((a.tag pg adv q).terminalCore g u) ∨
      ∃ i : Fin (q-4), (a.offerAt pg adv g u (seedBid c) i).target (u.2.2 (Suffix.idx i))) :
    a.WalkTest pg adv g u (seedBid c) η T := by
  let f := Forward.ofOrdered ordered
  refine ⟨⟨f.link, f.prior, f.unique⟩, price.trans (a.short_budget pg adv g u c), ?_⟩
  intro he
  rcases event he with e | ⟨i,hit⟩
  · exact Or.inl e
  · exact Or.inr ⟨i, ok.seed.all padding (a.walkViews pg adv g u i), hit⟩

end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
