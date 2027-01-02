import Uniform2752NonceMovedRoom

/-! NonceMovedRoom2752. -/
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
variable {D : Finset Query} (sk : SecretKey)

open _root_.Alias29.U2752 (SignerLog)
open _root_.Alias29.U2754.Images (unpackCoefficients)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.ConcreteKernel (DecodedKernel)
open _root_.Uniform2752.Reader.ConcreteKernel.Marginal (Flat slots splitSlots label)
open Uniform2754.Compiler
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel (liftedMove2752 liftedMove2752_coin liftedPerm2752 liftedPerm2752_coin)
variable {J Z : Type} [Fintype Z] [DecidableEq J]
    (T : Tags J Z) (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    {B Y : Type} [Fintype B] [Fintype Y]
    {ker : B → Tables D → SeedWords × SaltWords × Y → ℚ} (dk : DecodedKernel ker)
    (flat : Flat ker)
variable (base : FixedTickets T a (Tp (min 4 (Q - 2))) → B)
    (sites : ∀ k b, request (installationSeed k) b ∈ D)
    (M : Half → Half → FixedTickets T a (Tp (min 4 (Q - 2))) → Words → Tables D → D → Prop)
    (stable : ∀ i j t v h z, M i j t v (overlay (M i j t v h) h z) = M i j t v h)
    (safe : ∀ i j t v h (q : ↥D), Gen (key i j) q.val → ¬ M i j t v h q)

variable {K V : Type} (F : J → Failures)
    (fresh : Rows T a D (Fin dk.N) → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D (Fin dk.N) //
        rowBase T a D (Fin dk.N) e = b ∧ oldEligible F T a D (Fin dk.N) e = l} =
      Fintype.card {e : Rows T a D (Fin dk.N) //
        rowBase T a D (Fin dk.N) e = b ∧ fresh e = l})
    (P : Template K V (eligible F T a D (Tp (min 4 (Q - 2)) × Fin dk.N)))

include flat stable safe in
theorem liftedRoom
    (mask : ∀ i j u,
      let e := liftedMove2752 F T a D Q (Fin dk.N) fresh same u
      M i j (unshuffle T a _ dk.N e).1 (decoded T a _ dk base e) e.2.2.1 =
        P.mask i j D u)
    (fixed : ∀ i j u q, ¬ P.mask i j D u q →
      let e := liftedMove2752 F T a D Q (Fin dk.N) fresh same u
      physical (key i j) (sites (key i j)) e.2.1.1 (joinWords (decoded T a _ dk base e))
        e.2.2.1 q = P.fixedTable i j D u q) :
    P.room (coinAt T a D _) (originalAt T a D _ installationSeed sites) (Q - 6) :=
  movedRoom T a (Tp (min 4 (Q - 2))) dk flat base sites M stable safe P (Q - 6)
    (liftedMove2752 F T a D Q (Fin dk.N) fresh same)
    (liftedMove2752_coin F T a D Q (Fin dk.N) fresh same) mask fixed

include flat stable safe in
theorem liftedColumnLaw
    (mask : ∀ i j u,
      let e := liftedMove2752 F T a D Q (Fin dk.N) fresh same u
      M i j (unshuffle T a _ dk.N e).1 (decoded T a _ dk base e) e.2.2.1 =
        P.mask i j D u)
    (fixed : ∀ i j u q, ¬ P.mask i j D u q →
      let e := liftedMove2752 F T a D Q (Fin dk.N) fresh same u
      physical (key i j) (sites (key i j)) e.2.1.1 (joinWords (decoded T a _ dk base e))
        e.2.2.1 q = P.fixedTable i j D u q) :
    Nonempty (ColumnLaw P (coinAt T a D _) (originalAt T a D _ installationSeed sites)) :=
  movedColumnLaw T a (Tp (min 4 (Q - 2))) dk flat base sites M stable safe P
    (liftedPerm2752 F T a D Q (Fin dk.N) fresh same)
    (liftedPerm2752_coin F T a D Q (Fin dk.N) fresh same) mask fixed

#print axioms liftedColumnLaw
#print axioms liftedRoom
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
