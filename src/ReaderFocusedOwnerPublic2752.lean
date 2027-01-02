import ReaderHT3InputTag2752
import Uniform2752NonceMixedReached
import Uniform2752NonceNormalizedStart

/-! Fit the exact public reads of the reached owner to the shifted focused hash. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Finset
open Alias29.U2752 (legacy2752 SignerLog)
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer.Callback (Back)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (result)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry focusedEntry_spec)
open Alias29.U2754.Images (Bank)
open Uniform2752.Digest (Place)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (shift)
open Uniform2752.Reader.FocusedOwner (E focus)
open Uniform2752.Reader.PM (quarter_book)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.QuarterShift (phiShift phiShift_off_quarter)
open Uniform2752.Reuse.Mask (layoutDeep)
open Uniform2752.Reuse.Mask.LogRows (ownerCarry)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (Ordered vectorAt physicalZeros)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
  (publicAt canonical atOne)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2900000

def focusedOwnerHash {D : Finset Query} (p : Place) (y : Tables D) : Hash :=
  Owner.extend p (focus E p (fun j => y ((layoutDeep D).leaf.block p j)))

theorem focused_public_eq_of_fitted (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : src.hash = u.reference (bank a Q))
    (fixed : DirectGate.Fixed src.menu) {p : Place} {q : Query}
    (pub : publicAt p q) :
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary) q = trial.h q := by
  let d : ↥(domain a Q) := ⟨q,bank a Q (Bank.included pub.1.1)⟩
  let j : (layoutDeep (domain a Q)).leaf.J p := ⟨d,pub.2⟩
  have coord : ((layoutDeep (domain a Q)).leaf.block p j).val = q := rfl
  have off : ¬ ∃ r, isQuarter r ∧ ringQuery r = q := by
    rintro ⟨r,_,eq⟩
    have low := pub.1.2.1
    rw [← eq] at low
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at low
    omega
  have kept : E p q := Or.inl off
  calc
    focusedOwnerHash p (shift a Q seed u.posteriorOrdinary) q =
        shift a Q seed u.posteriorOrdinary d := by
      unfold focusedOwnerHash
      rw [← coord, Owner.on_row, focus, coord, if_pos kept] <;> rfl
    _ = u.posteriorOrdinary d :=
      phiShift_off_quarter _ (quarter_book (bank a Q)) _ _ d off
    _ = u.reference (bank a Q) q := (u.reference_on_row (bank a Q) d pub.2).symm
    _ = trial.h q := by
      rw [← ref]
      obtain ⟨_,_,_,_,_,_,_,r,attached,_,keep⟩ := fit
      exact (DirectGate.read attached keep (bank a Q)
        (show DirectGate.Fixed (r.menu src.menu src.hash) from fixed) pub.1).symm

theorem ownerExitOne_of_fitted_offer (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : src.hash = u.reference (bank a Q))
    (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {v t : MachineState} (offer : ReturnedOffer x v t)
    (sameHash : x.h = trial.h)
    (start : LocalSeek x.p (result x .ht0).2.2
      (focusedEntry I x.p (ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p
        (shift a Q seed u.posteriorOrdinary))))
    (sameVector : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (canonical x.p) (focusedOwnerHash x.p (shift a Q seed u.posteriorOrdinary))) :
    let y := shift a Q seed u.posteriorOrdinary
    let C := paidBase (bank a Q) I
    C.ownerExitOne x.p (ownerCarry (bank a Q) C x.p y)
      (fun j => y ((layoutDeep (domain a Q)).leaf.block x.p j)) := by
  intro y C
  let c := ownerCarry (bank a Q) C x.p y
  let b := focusedEntry I x.p c
  let g := focusedOwnerHash x.p y
  obtain ⟨_,_,_,_,_,_,_,high,_,_⟩ := focusedEntry_spec I x.p c
  have agree : ∀ q, publicAt x.p q → g q = x.h q := by
    intro q pub
    rw [sameHash]
    exact focused_public_eq_of_fitted a Q u seed src fit ref fixed pub
  obtain ⟨_,_,n,path,_,back⟩ := offer.mixedReturn (input := I) (g := g)
    (b := b) start high sameVector agree
  change Owner.first Owner.zeroExit g b
  exact ⟨n,atOne path.1 (backPC back) back.2⟩

/-- Replay the exact normalized endpoint using only public and observed-rank replies. -/
theorem ownerExitOne_of_fitted_observed_offer (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (ref : src.hash = u.reference (bank a Q))
    (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {v t : MachineState} (offer : ReturnedOffer x v t)
    (sameHash : x.h = trial.h) :
    let y := shift a Q seed u.posteriorOrdinary
    let C := paidBase (bank a Q) I
    let c := ownerCarry (bank a Q) C x.p y
    let b := focusedEntry I x.p c
    let z := physicalZeros x.sk x.h x.p
    let g := focusedOwnerHash x.p y
    LocalSeek x.p (result x .ht0).2.2 b →
    (∀ r, Ordered.observed x.p z x.h b True = some r →
      ∀ o t i k, r.present o t i →
        Ordered.focused x.p z x.h (ringQuery (Ordered.dependency (vectorAt x.p z x.h) o t i k)) =
          g (ringQuery (Ordered.dependency (vectorAt x.p z x.h) o t i k))) →
    C.ownerExitOne x.p c (fun j => y ((layoutDeep (domain a Q)).leaf.block x.p j)) := by
  intro y C c b z g start ranks
  obtain ⟨_,_,_,_,_,_,_,high,_,_⟩ := focusedEntry_spec I x.p c
  obtain ⟨r,seen⟩ :=
    deterministic_normalized_observation I x v t b offer start high True trivial
  have checked : Ordered.checked x.p (Ordered.focused x.p z x.h) b True
      (Ordered.allowed (vectorAt x.p z x.h)) = some r := seen
  have replay : Ordered.checked x.p g b True (fun _ _ => True) = some r := by
    refine Ordered.checkedReplay checked trivial ?_
    intro q valid
    refine ⟨?_,trivial⟩
    rcases valid with pub | ⟨o,t,i,k,mem,rfl⟩
    · calc
        Ordered.focused x.p z x.h q = x.h q := Ordered.focusedSame z x.h (.inl pub)
        _ = g q := by
          rw [sameHash]
          exact (focused_public_eq_of_fitted a Q u seed src fit ref fixed pub).symm
    · exact ranks r seen o t i k mem
  obtain ⟨n,atN,_⟩ := Ordered.checkedSome replay
  change Owner.first Owner.zeroExit g b
  exact ⟨n,atN.1⟩

#print axioms focused_public_eq_of_fitted
#print axioms ownerExitOne_of_fitted_offer
#print axioms ownerExitOne_of_fitted_observed_offer

end
end Uniform2752.Reader.Prep.Measure.Snapshot
