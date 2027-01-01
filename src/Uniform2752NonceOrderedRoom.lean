import Uniform2752NonceAllMember
import Uniform2752NonceLiftedRoom
import Uniform2752NonceWinnerCapacity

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
open _root_.Uniform2752.Reader.ConcreteKernel.Marginal (Flat label)
open _root_.Uniform2752.Reader.SourceObservation (stripPrefix)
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

section AllRowMask
variable {R : Type}
    (input : ShrincsGolf.Input legacy2752.sizes .sign) (hb : Bank.book ⊆ D)
    (X : PointOwner) (b : Menu Supplier.Var)

/-- The nonce mask at fixed ticket and word coordinates, on every table. -/
def allRowMask (i j : Half) (t : FixedTickets T a R) (v : Words) :
    Tables D → D → Prop :=
  AllRow.mask input hb t.2.1.1 { X with seed := v.1 } b (key i j)

theorem allRowMask_stable (i j : Half)
    (t : FixedTickets T a R) (v : Words)
    (cover : ∀ k, request (installationSeed (key i j)) k ∈ D) (h z : Tables D) :
    allRowMask T a input hb X b i j t v (overlay (allRowMask T a input hb X b i j t v h) h z) =
      allRowMask T a input hb X b i j t v h :=
  AllRow.stable input hb t.2.1.1 { X with seed := v.1 } b (key i j) cover h z

theorem allRowMask_safe (i j : Half)
    (t : FixedTickets T a R) (v : Words) (h : Tables D) (q : D)
    (gen : Gen (key i j) q.val) :
    ¬ allRowMask T a input hb X b i j t v h q :=
  AllRow.safe input hb t.2.1.1 { X with seed := v.1 } b (key i j) h q gen

#print axioms allRowMask
#print axioms allRowMask_stable
#print axioms allRowMask_safe
end AllRowMask

variable (input : ShrincsGolf.Input legacy2752.sizes .sign) (hb : Bank.book ⊆ D)
    (X : PointOwner) (b : Menu Supplier.Var)
    (d : DirectData (Member F T a D ((Tp (min 4 (Q - 2))) × Fin dk.N))) (f : OwnerInputs (Member F T a D ((Tp (min 4 (Q - 2))) × Fin dk.N)))

theorem decodedRawBase_stripPrefix
    {kerRaw : RawTable → Tables D → SeedWords × SaltWords × Y → ℚ}
    (dkRaw : DecodedKernel kerRaw)
    (e : Rows T a D (Tp (min 4 (Q - 2)) × Fin dkRaw.N)) :
    let r := (stripPrefix T a D Q (Fin dkRaw.N) e).1
    decoded T a (Tp (min 4 (Q - 2))) dkRaw (fun t => t.2.1.1) e =
      label (dkRaw.dec r.2.1.1 r.2.2.1 r.2.2.2.2) := rfl

def movedLabel (u : (Member F T a D ((Tp (min 4 (Q - 2))) × Fin dk.N))) :=
  decoded T a (Tp (min 4 (Q - 2))) dk base (liftedMove2752 F T a D Q (Fin dk.N) fresh same u)

structure Pinned : Prop where
  words : ∀ u, movedLabel T a Q dk base F fresh same u = ((d.row u).seed,(d.row u).signing.salt)
  one : ∀ u, X.one = f.one u
  two : ∀ u, X.two = f.two u
  recorded : ∀ u, b.recorded = (d.row u).input.recorded
  examined : ∀ u, b.examined = (d.row u).input.examined
  keep : ∀ u, b.keep = (d.row u).input.keep
  fixed : ∀ u, b.fixed = (d.row u).input.fixed

theorem orderedLiveMask (pin : Pinned T a Q dk base F fresh same X b d f) :
    letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
    ∀ i j u,
      let e := liftedMove2752 F T a D Q (Fin dk.N) fresh same u
      allRowMask T a input hb X b i j (unshuffle T a _ dk.N e).1
        (decoded T a _ dk base e) e.2.2.1 =
          (directPlan hb Q sites (orderedData d (offerInputs input f))).mask i j D u := by
  intro inst i j u e
  letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
  have raw : e.2.1.1 = u.val.2.1.1 :=
    liftedPerm2752_raw F T a D Q (Fin dk.N) fresh same u.val
  change AllRow.mask input hb e.2.1.1
    { X with seed := (movedLabel T a Q dk base F fresh same u).1 } b
    (key i j) (MemberTab.tab u) = _
  rw [raw,pin.words]
  refine Eq.trans ?_ (AllRow.memberMask input d f hb Q sites u i j)
  exact AllRow.mask_congr input hb
    (x := {X with seed := (d.row u).seed}) (y := pointAt d f u)
    (b := b) (c := (d.row u).input) rfl (pin.one u) (pin.two u)
    (pin.recorded u) (pin.examined u) (pin.keep u) (pin.fixed u) _ _ _

theorem orderedLiveFixed (pin : Pinned T a Q dk base F fresh same X b d f) :
    letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
    let P := directPlan hb Q sites (orderedData d (offerInputs input f))
    ∀ i j u q, ¬ P.mask i j D u q →
      let e := liftedMove2752 F T a D Q (Fin dk.N) fresh same u
      physical (key i j) (sites (key i j)) e.2.1.1 (joinWords (decoded T a _ dk base e))
        e.2.2.1 q = P.fixedTable i j D u q := by
  intro inst P i j u q off e
  letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
  have raw : e.2.1.1 = u.val.2.1.1 :=
    liftedPerm2752_raw F T a D Q (Fin dk.N) fresh same u.val
  change physical (key i j) (sites (key i j)) e.2.1.1
    (joinWords (movedLabel T a Q dk base F fresh same u)) (MemberTab.tab u) q = _
  rw [raw,pin.words]
  exact AllRow.memberFixed (orderedData d (offerInputs input f)) hb Q sites u i j q off

include flat in
theorem orderedRoom (pin : Pinned T a Q dk base F fresh same X b d f) :
    letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
    Room (directRows (orderedData d (offerInputs input f)) hb) Q sites := by
  letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
  exact liftedRoom T a Q dk flat base sites (allRowMask T a input hb X b)
    (fun i j t v => allRowMask_stable T a input hb X b i j t v (sites (key i j)))
    (allRowMask_safe T a input hb X b)
    F fresh same (directPlan hb Q sites (orderedData d (offerInputs input f)))
    (orderedLiveMask T a Q dk base sites F fresh same input hb X b d f pin)
    (orderedLiveFixed T a Q dk base sites F fresh same input hb X b d f pin)

include flat in
theorem orderedColumnLaw (pin : Pinned T a Q dk base F fresh same X b d f) :
    letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
    Nonempty (ColumnLaw (directPlan hb Q sites (orderedData d (offerInputs input f)))
      (coinAt T a D _) (originalAt T a D _ installationSeed sites)) := by
  letI := liftedMemberTab2752 F T a D Q (Fin dk.N) fresh same
  exact liftedColumnLaw T a Q dk flat base sites (allRowMask T a input hb X b)
    (fun i j t v => allRowMask_stable T a input hb X b i j t v (sites (key i j)))
    (allRowMask_safe T a input hb X b)
    F fresh same (directPlan hb Q sites (orderedData d (offerInputs input f)))
    (orderedLiveMask T a Q dk base sites F fresh same input hb X b d f pin)
    (orderedLiveFixed T a Q dk base sites F fresh same input hb X b d f pin)

#print axioms orderedColumnLaw
#print axioms decodedRawBase_stripPrefix
#print axioms orderedLiveMask
#print axioms orderedLiveFixed
#print axioms orderedRoom
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
