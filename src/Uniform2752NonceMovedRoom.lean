import Uniform2752NonceFreshLaw
import ReaderMenuMaskStable2752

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
variable {J Z : Type} [Fintype Z] [DecidableEq J]
    (T : Tags J Z) (a : Adversary SignerLog.sub.sizes) (R : Type)
    {B Y : Type} [Fintype B] [Fintype Y]
    {ker : B → Tables D → SeedWords × SaltWords × Y → ℚ} (dk : DecodedKernel ker)
    (flat : Flat ker)
variable (base : FixedTickets T a R → B)
    (sites : ∀ k b, request (installationSeed k) b ∈ D)
    (M : Half → Half → FixedTickets T a R → Words → Tables D → D → Prop)
    (stable : ∀ i j t v h z, M i j t v (overlay (M i j t v h) h z) = M i j t v h)
    (safe : ∀ i j t v h (q : ↥D), Gen (key i j) q.val → ¬ M i j t v h q)

variable {K V : Type} [Fintype R] {live : Rows T a D (R × Fin dk.N) → Prop}
    (P : Template K V live)

include flat stable safe in
theorem movedRoom (n : ℕ)
    (move : {e // live e} ↪ Rows T a D (R × Fin dk.N))
    (coin : ∀ u, coinAt T a D _ (move u) = coinAt T a D _ u.val)
    (mask : ∀ i j u,
      M i j (unshuffle T a R dk.N (move u)).1 (decoded T a R dk base (move u)) (move u).2.2.1 =
        P.mask i j D u)
    (fixed : ∀ i j u q, ¬ P.mask i j D u q →
      physical (key i j) (sites (key i j)) (move u).2.1.1 (joinWords (decoded T a R dk base (move u)))
        (move u).2.2.1 q = P.fixedTable i j D u q) :
    P.room (coinAt T a D _) (originalAt T a D _ installationSeed sites) n := by
  let C := freshCoordinates T a R dk flat base sites M stable safe
  refine room_of_transport P (coinAt T a D _) (originalAt T a D _ installationSeed sites)
    n (fun i j => (C i j).sample) (fun i j => (C i j).count) move coin
    (fun _ _ _ => Equiv.refl _) ?_
  intro i j u z
  change overlay
    (M i j (unshuffle T a R dk.N (move u)).1 (decoded T a R dk base (move u)) (move u).2.2.1)
    (physical (key i j) (sites (key i j)) (move u).2.1.1 (joinWords (decoded T a R dk base (move u)))
      (move u).2.2.1) z = _
  rw [mask i j u]
  funext q
  by_cases hit : P.mask i j D u q
  · simp only [overlay,if_pos hit]
  · simp only [overlay,if_neg hit]
    exact fixed i j u q hit

#print axioms movedRoom
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
