import ReaderInstalledSites2752

/-! A total trial family with the actual service at every usable copy.
ReaderInstalledProducer2752 §11. -/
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

def silent : Service size (Empty × Coord) where
  grant _ _ _ := false
  sign _ _ _ := none
  answer _ _ _ := 0

variable {Ω V : Type} {D : Finset Query} (a : Adversary size) (Q : ℕ)
    (B : Draw Ω Empty V (Q-6) D)
    (inside : trialSites a Q ⊆ D)
    (pk : Ω × Half × Half → PublicKey)
    (kept : {o // B.usable o} → P → Prop)

def trial (z : Ω × Half × Half) : Trial Empty where
  sk := key z.2.1 z.2.2
  h := extend D ∅ (B.lastTable z.1 z.2.1 z.2.2)
  D := D
  c := B.coins z.1
  adv := a
  pk := pk z
  Q := Q
  p := if u : B.usable z.1 then gridServiceP B.layer B.suffix ⟨z.1,u⟩ else silent
  x := if u : B.usable z.1 then B.labels ⟨z.1,u⟩ else fun x => nomatch x.1
  E := if u : B.usable z.1 then
    gridIEP B.layer B.suffix B.tree B.labels B.gate ⟨z.1,u⟩ z.2.1 z.2.2
    else fun _ => True
  P := point2752
  kept := if u : B.usable z.1 then kept ⟨z.1,u⟩ else fun _ => False
  cover m q hit := inside (honest_mem a Q (key z.2.1 z.2.2) m (extend D ∅ (B.lastTable z.1 z.2.1 z.2.2)) q hit)


theorem onDraw (z : Ω × Half × Half) (u : B.usable z.1)
    (same : treeAt a Q (B.coins z.1) (pk z) = B.tree ⟨z.1,u⟩)
    (coin : ∃ c, B.coins z.1 = (coinSample a).out c) :
    OnDraw (trial a Q B inside pk kept z) B ⟨z.1,u⟩ z.2.1 z.2.2 := by
  refine ⟨rfl,rfl,rfl,dif_pos u,same,dif_pos u,dif_pos u,?_⟩
  change rawScope (key z.2.1 z.2.2) (treeAt a Q (B.coins z.1) (pk z)) ⊆ D
  obtain ⟨c,eq⟩ := coin
  rw [eq]
  exact fun _ h => inside (tree_mem a Q _ c _ h)

theorem trialOff (z : Ω × Half × Half) (off : ¬ B.usable z.1) :
    ∀ i, (trial a Q B inside pk kept z).E i := by
  intro i
  simp only [trial,dif_neg off]

theorem trialKept (z : Ω × Half × Half) (u : B.usable z.1) :
    (trial a Q B inside pk kept z).kept = kept ⟨z.1,u⟩ := dif_pos u

theorem trialPoint (z : Ω × Half × Half) :
    (trial a Q B inside pk kept z).P = point2752 ∧ (trial a Q B inside pk kept z).P.h = 197 ∧ (trial a Q B inside pk kept z).P.T = 75723 := ⟨rfl,rfl,rfl⟩

theorem trialCommon (y z : Ω × Half × Half)
    (secret : key y.2.1 y.2.2 = key z.2.1 z.2.2)
    (coins : B.coins y.1 = B.coins z.1) (publicKey : pk y = pk z) :
    (trial a Q B inside pk kept y).sk = (trial a Q B inside pk kept z).sk ∧ (trial a Q B inside pk kept y).tree = (trial a Q B inside pk kept z).tree ∧ (trial a Q B inside pk kept y).N = (trial a Q B inside pk kept z).N := by
  refine ⟨secret,?_,rfl⟩
  change treeAt a Q (B.coins y.1) (pk y) = treeAt a Q (B.coins z.1) (pk z)
  rw [coins,publicKey]

#print axioms onDraw
#print axioms trialOff
#print axioms trialKept
#print axioms trialPoint
#print axioms trialCommon
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
