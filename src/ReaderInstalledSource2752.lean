import ReaderInstalledOrdinary2752
import SignLogInstalledGridColumn2752

/-! Common record, genuine overrides and full gate. ReaderInstalledProducer2752 §5. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial)
open Channel Channel.Live
open Physical (Locator releasedAt isQuarter packed position_inj)
open Uniform2754.Calls.Wire (Position Ring widen)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (Ordinary)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images (request)
open _root_.Alias29.Contest (extend)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

structure Row (V : Type) where
  menu : Menu V
  seed : Loc → BitVec 256
  salt : Message → BitVec 256
  tree : Raw CappedWriter.size Bool

variable {V : Type}

structure Attached (d : Menu V) (S : Loc → BitVec 256) (h : Hash)
    (sk : SecretKey) (G : ReaderGateP CappedWriter.size Empty V) : Prop where
  layer : G.Δ = d.layer S h
  quarter : G.Q = d.Q S h
  release : G.zavail = d.release h
  families : G.fams = d.four S h
  key_eq : G.sk = sk
  seeds : ∀ q, Gen sk q → ∀ c, deepAt G.Δ q = some c → c.2.2.val = 0 → G.T q = S c.1

theorem Attached.full {d : Menu V} {S : Loc → BitVec 256} {h : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}
    (a : Attached d S h sk G) (z : WordMap (freeP G.fams G.Δ G.sk)) :
    Attached d S h sk (fullGate G z) := by
  refine ⟨a.layer,a.quarter,a.release,a.families,a.key_eq,?_⟩
  intro q g c e y
  have gen : Gen G.sk q := a.key_eq.symm ▸ g
  exact (fullGate_genuine G z gen).trans (a.seeds q g c e y)

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary CappedWriter.size} {D : Finset Query} {R : Type}
    (rows : Member F T a D R → Row V)
variable [MemberTab (Member F T a D R) D]

def source : GenuineSource F T a D R Empty V where
  recordAt u := (rows u).menu.ordinary (rows u).seed (extend D ∅ (MemberTab.tab u))
  seedAt u := (rows u).seed
  saltAt u := (rows u).salt
  tree u := (rows u).tree
  labels _ x := nomatch x.1

theorem agree (u : Member F T a D R) :
    (fun q : D => ((source rows).recordAt u).Δ.bg q.val) = (MemberTab.tab u) := by
  funext q
  change extend D ∅ (MemberTab.tab u) q.val = _
  simp only [extend,dif_pos q.property]
  rfl

variable (sites : ∀ sk b, request (installationSeed sk) b ∈ D)

theorem attached (u : Member F T a D R) (i j : Half) :
    Attached (rows u).menu (rows u).seed (extend D ∅ (MemberTab.tab u)) (key i j)
      (((source rows).template sites).gate u i j) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro q g c e y
  exact ((source rows).recordAt u).installed_seed D (key i j) (sites (key i j))
    u.val.2.1.1 (rows u).seed (rows u).salt q g (c := c) e y

variable [Fintype R] (n : ℕ)
    (back : LocalPool (Rows T a D R) D n → Half → Half → Tables D)

theorem attachedExpanded
    (ω : {o // (((source rows).template sites).expanded n back).usable o}) (i j : Half) :
    let t := (((source rows).template sites).link n).symm ω
    Attached (rows t.1).menu (rows t.1).seed (extend D ∅ (MemberTab.tab t.1)) (key i j)
      ((((source rows).template sites).expanded n back).gate ω i j) := by
  let P := (source rows).template sites
  let t := (P.link n).symm ω
  exact (attached rows sites t.1 i j).full
    (swapCells t.2.1 (P.decode i j t.1 t.2.2.1).2).2

#print axioms Attached.full
#print axioms source
#print axioms agree
#print axioms attached
#print axioms attachedExpanded
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
