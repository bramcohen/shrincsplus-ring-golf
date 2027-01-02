import Uniform2752NonceAllowance

/-! Supply the two reader inequalities for the selected installed population. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

open _root_.Alias29.Contest.SaltWire (Salt)
open ReaderService (TicketRow)
open TicketRow (Key Table)

namespace ReaderAllowance
variable {Ω : Type} [Fintype Ω] (live : Ω → Prop) (star mid : Ω → Half → Half → ℚ)
    (I : Ω → Half → Half → Prop)

def Inputs :=
  (∑ o, ∑ i, ∑ j, ind (I o i j)) ≤
    ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500 +
      119808 * Short2755.Windows.floorQ * (∑ o, ∑ i, ∑ j, count live star mid o i j) ∧
  ∀ o, 119808 * (∑ i, ∑ j, count live star mid o i j) ≤
      (∑ i, ∑ j, star o i j) + 119808 * (∑ i, ∑ j, mid o i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ live o)

theorem inputs {ε : ℚ} (mass : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω)
    {k : ℚ}
    (hi : (∑ o, ∑ i, ∑ j, ind (I o i j)) ≤
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500 + 119808 * Short2755.Windows.floorQ * k)
    (hk : 119808 * k ≤ (∑ o, ∑ i, ∑ j, star o i j) + 119808 * (∑ o, ∑ i, ∑ j, mid o i j) +
      3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128))) :
    Inputs live star mid I := by
  refine ⟨hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ?_)),
    fun o => (row live star mid o).le⟩
  · rw [← total live star mid mass] at hk
    exact le_of_mul_le_mul_left hk (by norm_num)
  · unfold Short2755.Windows.floorQ
    positivity

#print axioms inputs
end ReaderAllowance

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
