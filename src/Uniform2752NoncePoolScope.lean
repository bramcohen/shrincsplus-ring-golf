import Uniform2752NonceGrantCount
import SignLogInstalledGridColumn2752

/-! One scope and exact lost mass for the compiled draw. See NonceCount2752.md. -/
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

namespace PopulationScope
variable (a : Adversary size) (Q : ℕ)

def extra : Finset Query :=
  Bank.book ∪ trialSites a Q ∪
    (univ : Finset (ZMod (2^92) × Message)).image (fun t => msg t.1 t.2)

def domain := scope a (extra a Q)

theorem bank : Bank.book ⊆ domain a Q :=
  fun _ h => scope_extra a _ (mem_union.mpr (.inl (mem_union.mpr (.inl h))))

theorem trials : trialSites a Q ⊆ domain a Q :=
  fun _ h => scope_extra a _ (mem_union.mpr (.inl (mem_union.mpr (.inr h))))

theorem messages (r : ZMod (2^92)) (m : Message) : msg r m ∈ domain a Q :=
  scope_extra a _ (mem_union.mpr (.inr (mem_image.mpr ⟨(r,m),mem_univ _,rfl⟩)))

theorem sites (sk : SecretKey) (b : Address) : request (installationSeed sk) b ∈ domain a Q :=
  scope_request a _ sk b

#print axioms bank
#print axioms trials
#print axioms messages
#print axioms sites
end PopulationScope

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)


variable [Nonempty R] {keys : ProbComp J}

theorem unusableMass (rep : T.Represents keys) :
    (Fintype.card {o // ¬ (installedDraw rows Q sites back).usable o} : ℚ) =
      lostMass F T * Fintype.card (carrier rows Q sites) := by
  let P := plan (compiled rows Q) sites
  letI : Nonempty P.spare := P.hasSpare
  exact carrier_count F T a D P.aux (Q-6) rep

#print axioms unusableMass
end SignedRow

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
