import Uniform2752NonceOrderedRoom

/-! NonceOrderedRoom2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DirectColumn

open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open _root_.Alias29.U2754.Images (request Address RawTable install select scatter untouched)
open _root_.Alias29.Images.FieldTree (packHdr0)
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

open _root_.Alias29.U2752 (legacy2752 SignerLog)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.ConcreteKernel (DecodedKernel liftedMemberTab2752 liftedPerm2752_raw)
open _root_.Uniform2752.Reader.ConcreteKernel.Marginal (Flat)
open SignedRow
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel (liftedMove2752 liftedMove2752_coin)
variable {D : Finset Query} {J Z : Type} [Fintype Z] [DecidableEq J]
    (T : Tags J Z) (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    {B Y : Type} [Fintype B] [Fintype Y]
    {ker : B → Tables D → SeedWords × SaltWords × Y → ℚ} (dk : DecodedKernel ker)
    (flat : Flat ker)
variable (base : FixedTickets T a (Tp (min 4 (Q - 2))) → B)
    (sites : ∀ k b, request (installationSeed k) b ∈ D)
variable (F : J → Failures)
    (fresh : Rows T a D (Fin dk.N) → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D (Fin dk.N) //
        rowBase T a D (Fin dk.N) e = b ∧ oldEligible F T a D (Fin dk.N) e = l} =
      Fintype.card {e : Rows T a D (Fin dk.N) //
        rowBase T a D (Fin dk.N) e = b ∧ fresh e = l})

open Uniform2754.Compiler
open _root_.Alias29.U2754.Images
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
variable (input : ShrincsGolf.Input legacy2752.sizes .sign) (hb : Bank.book ⊆ D)
    (X : PointOwner) (b : Menu Supplier.Var)
    (d : DirectData (Member F T a D ((Tp (min 4 (Q - 2))) × Fin dk.N))) (f : OwnerInputs (Member F T a D ((Tp (min 4 (Q - 2))) × Fin dk.N)))

def pinData : DirectData (Member F T a D ((Tp (min 4 (Q - 2))) × Fin dk.N)) :=
  {d with row := fun u =>
    let r := d.row u
    let v := movedLabel T a Q dk base F fresh same u
    {r with seed := v.1, signing := {r.signing with salt := v.2},
      input := {r.input with recorded := b.recorded, examined := b.examined,
        keep := b.keep, fixed := b.fixed}}}

def fixedReplies {M : Type} (x : PointOwner) (y : OwnerInputs M) : OwnerInputs M :=
  {y with one := fun _ => x.one, two := fun _ => x.two}

include flat in
theorem pinnedRoom :
    letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
    let d' := pinData T a Q dk base F fresh same b d
    let f' := fixedReplies X f
    Room (directRows (orderedData d' (offerInputs input f')) hb) Q sites ∧
      Room (directRows (winnerOrdered input d' f' hb Q) hb) Q sites := by
  letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
  let d' := pinData T a Q dk base F fresh same b d
  let f' := fixedReplies X f
  have ord := orderedRoom T a Q dk flat base sites F fresh same input hb X b d' f'
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
     fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact ⟨ord, (winnerRoom_iff input d' f' hb Q sites).mpr ord⟩

include flat in
theorem concrete_columnLaw :
    letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
    let d' := pinData T a Q dk base F fresh same b d
    let f' := fixedReplies X f
    Nonempty (ColumnLaw (directPlan hb Q sites (winnerOrdered input d' f' hb Q))
      (coinAt T a D _) (originalAt T a D _ installationSeed sites)) := by
  letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
  let d' := pinData T a Q dk base F fresh same b d
  let f' := fixedReplies X f
  obtain ⟨L⟩ := orderedColumnLaw T a Q dk flat base sites F fresh same input hb X b d' f'
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
     fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact ⟨winnerColumnLaw input d' f' hb Q sites L⟩

#print axioms concrete_columnLaw
#print axioms pinnedRoom
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
