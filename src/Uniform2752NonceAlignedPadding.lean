import Uniform2752NonceDeskForced
import Uniform2752NonceTagTransport

/-! The tag alignment supplies the common padding coordinate for the desk tests. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf Finset
open CappedWriter (size)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.ConcreteKernel (cleanTab)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low padQ_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open ReaderService (padding)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

namespace SignedRow

variable {D : Finset Query}

theorem cleanTab_padding (h : Tables D) (hp : padding ∈ D) :
    cleanTab h ⟨padding, hp⟩ = h ⟨padding, hp⟩ := by
  have pad_low : padding.2.toNat % 256 = 255 := padQ_low
  have plain : padding.2.toNat % 256 ≠ 3 := by omega
  have offQuarter : ¬ ∃ r, isQuarter r ∧ ringQuery r = padding := by
    rintro ⟨r, _, same⟩
    have low := congrArg (fun q : Query => q.2.toNat % 256) same
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at low
    omega
  simp only [cleanTab, if_neg plain, Uniform2752.Reader.PM.mask, if_neg offQuarter]

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
  {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R]
  [MemberTab (Member F T a D R) D] {Q : ℕ} {B I : Type}
  {xs : I → PaidCopy (Member F T a D R) B (Q - 6)} {tags : B → TagRecord D}

theorem padCoordinate_of_memberAlignment (aligned : MemberAlignment Q xs tags) :
    PadCoordinate Q xs := by
  intro i j same hp
  have cleanEq :
      cleanTab (MemberTab.tab (xs i).member) = cleanTab (MemberTab.tab (xs j).member) := by
    rw [← (aligned i).2.1, ← (aligned j).2.1, same]
  have padEq := congrFun cleanEq (⟨padding, hp⟩ : D)
  simpa only [cleanTab_padding] using padEq

#print axioms cleanTab_padding
#print axioms padCoordinate_of_memberAlignment
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
