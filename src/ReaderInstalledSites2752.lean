import ReaderInstalledExpanded2752

/-! Scope all possible honest and compiled trial requests before placement.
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
open Finset
attribute [local irreducible] footprint

def treeAt (a : Adversary size) (Q : ℕ) (c : Coins) (pk : PublicKey) :=
  ReaderService.pad starQuery 3115008 (compile programs (underCap a (Q-2)) c pk)

def honestQueries : Finset Query :=
  univ.biUnion fun sk : SecretKey => univ.biUnion fun m : Message =>
    footprint (liftM (sub.honest sk m) : OracleComp World HonestResult)

variable (a : Adversary size) (Q : ℕ)

def trialSites : Finset Query :=
  honestQueries ∪ univ.biUnion fun sk : SecretKey =>
    univ.biUnion fun c : (coinSample a).I => univ.biUnion fun k : PublicKey =>
      rawScope sk (treeAt a Q ((coinSample a).out c) k)

theorem honest_mem (sk : SecretKey) (m : Message) (h : Hash)
    (q : Query) (hit : q ∈ queryList h (sub.honest sk m)) :
    q ∈ trialSites a Q := by
  apply mem_union.mpr
  exact .inl (mem_biUnion.mpr ⟨sk,mem_univ _,mem_biUnion.mpr ⟨m,mem_univ _,
    Uniform2752.Asked.calls_subset_footprint h (sub.honest sk m) q hit⟩⟩)

theorem tree_mem (sk : SecretKey) (c : (coinSample a).I) (k : PublicKey) :
    rawScope sk (treeAt a Q ((coinSample a).out c) k) ⊆ trialSites a Q := by
  intro q hit
  apply mem_union.mpr
  exact .inr (mem_biUnion.mpr ⟨sk,mem_univ _,mem_biUnion.mpr ⟨c,mem_univ _,
    mem_biUnion.mpr ⟨k,mem_univ _,hit⟩⟩⟩)

#print axioms honest_mem
#print axioms tree_mem
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
