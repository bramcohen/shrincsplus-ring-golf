import Uniform2752LocalFourFee
import Uniform2754ChainRimWarmBoard

/-! Statement and proofs; built by the lead before landing.

LocalFour section 4, third step: `placed1` is `placed` for the second fee. A label that carries an
assigned owner or a late slot is not idle, so there `fee1` is the installed `unitFee` and the
quotes of `earlyQuote` and `lateQuote` apply; every label of `rest` is idle (the picks are
nonempty), and there `fee1` is the warm weight, quoted by the hypothesis `idle1`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}
open Wide.History2754.Witness.Repeated
open Bands
variable {g : H → Status} {u : ℕ}
variable [DecidableEq D] (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A Z : Chart)
    (h : Clear g r b) (B : Finset Z.D)
    (x : Side (D ⊕ A.D) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)
local notation "y0" => (Assignment.pack B x)
local notation "f0" => (unitFee d root score A Z y0 u g)
local notation "f1" => (Pool.BatchData.fee1 d root score A Z u g r b y0)
local notation "cost" => (earlyMenu d root score A Z y0)
local notation "remainders" => (rest (Function.Embedding.trans (Prod.fst x) (pool h)) (later h y0))
local notation "q0" => Fintype.card H
local notation "n1" => Fintype.card (D ⊕ Chart.D A)
local notation "n2" => Fintype.card (Chart.D Z)





end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
