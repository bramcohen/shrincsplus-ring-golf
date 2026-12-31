import Uniform2752NonceReturnSupplier

/-! Construct the auxiliary row count required by the reader from aggregate nonce charges. See NonceCount2752.md. -/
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
variable {Ω : Type} (live : Ω → Prop) (star mid : Ω → Half → Half → ℚ)

def count (o : Ω) (i j : Half) :=
  (star o i j + 119808 * mid o i j + 3115008 * 2^40 * ind (¬ live o)) / 119808

theorem row (o : Ω) :
    119808 * (∑ i, ∑ j, count live star mid o i j) =
      (∑ i, ∑ j, star o i j) + 119808 * (∑ i, ∑ j, mid o i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ live o) := by
  have card : (Fintype.card Half : ℚ) = 2^128 := by rw [Fintype.card_fin]; norm_cast
  have cell (i j : Half) : 119808 * count live star mid o i j =
      star o i j + 119808 * mid o i j + 3115008 * 2^40 * ind (¬ live o) := by
    unfold count
    ring
  simp only [Finset.mul_sum,cell,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,card,Nat.cast_pow,Nat.cast_ofNat]
  ring

variable [Fintype Ω]

theorem missed : (∑ o, ind (¬ live o)) = (Fintype.card {o // ¬ live o} : ℚ) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z => ¬ live z)]
  have full : (∑ z : {o // ¬ live o}, ind (¬ live z.val)) = ∑ _ : {o // ¬ live o}, (1 : ℚ) :=
    sum_congr rfl (fun z _ => if_pos z.property)
  have zero : (∑ z : {o // ¬ ¬ live o}, ind (¬ live z.val)) = 0 :=
    sum_eq_zero (fun z _ => if_neg z.property)
  rw [full,zero,add_zero,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem total {ε : ℚ}
    (mass : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω) :
    119808 * (∑ o, ∑ i, ∑ j, count live star mid o i j) =
      (∑ o, ∑ i, ∑ j, star o i j) + 119808 * (∑ o, ∑ i, ∑ j, mid o i j) +
        3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) := by
  rw [mul_sum]
  simp_rw [row live star mid]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,missed live,mass]
  push_cast
  ring

#print axioms row
#print axioms missed
#print axioms total
end ReaderAllowance

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
