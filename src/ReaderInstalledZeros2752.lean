import ReaderInstalledRead2752
import Uniform2752NoncePhysical

/-! The retained secret and the deep subtable determine both operands. ReaderInstalledProducer2752 §6. -/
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

variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V} {D : Finset Query}

theorem seed_congr (S T : Loc → BitVec 256) (h : Hash)
    (agree : ∀ l, form l = .seed → S l = T l) : U S h = U T h := by
  funext l
  refine (measure height).wf.induction l ?_
  intro l ih
  have step : reply S h (U S h) l = reply T h (U S h) l := by
    unfold reply
    by_cases e : form l = .seed
    · rw [if_pos e,if_pos e,agree l e]
    · rw [if_neg e,if_neg e]
  rw [unfoldU S h l,unfoldU T h l,step,reply_eq T h (u := U S h) (v := U T h) (l := l) ih]

def deepHash (f : DeepDomain D → BitVec 256) : Hash := fun q =>
  if m : q ∈ D then
    if e : ∃ c : DCell, cellVal c = q.2.toNat then f ⟨⟨q,m⟩,e⟩ else 0
  else 0

def restriction (t : Tab D) : Hash := deepHash (D := D) (fun q => t q.val)

theorem restrict_packet (t : Tab D) (c : DCell) (mem : deepQuery c ∈ D) :
    restriction t (deepQuery c) = extend D ∅ t (deepQuery c) := by
  have e : ∃ v : DCell, cellVal v = (deepQuery c).2.toNat := ⟨c,encode_eq c⟩
  simp only [restriction,deepHash,extend,dif_pos mem,dif_pos e]
  rfl

def sampled (sk : SecretKey) (H : Hash) : Loc → BitVec 256 :=
  fun l => H (deepQuery (seedCell sk l))

variable {C : Type}

def compute (secret : C → SecretKey) (p : P) (b : C)
    (f : DeepDomain D → BitVec 256) : Zeros p := fun i =>
  let u := U (sampled (secret b) (deepHash f)) (deepHash f)
  let pair := locator (widen (packed p)) (siteIndex p i)
  (u pair.1,u pair.2)

variable (a : Attached d S h sk G) (keep : Keeps G D H)
    (cover : ∀ c, deepQuery c ∈ D)
include a keep cover

theorem recover (t : Tab D) (hash : H = extend D ∅ t) :
    U (sampled sk (restriction t)) (restriction t) = U S h := by
  have eq (c : DCell) : restriction t (deepQuery c) = H (deepQuery c) :=
    (restrict_packet t c (cover c)).trans (congrArg (fun f : Hash => f (deepQuery c)) hash.symm)
  refine (seed_congr _ S (restriction t) ?_).trans (labels_eq S h (restriction t) ?_).symm
  · intro l seed
    exact (eq (seedCell sk l)).trans (readSeed a keep cover l seed)
  · intro l ok ns
    exact ((eq (l,operands (U S h) l)).trans (readDeep a keep cover l ok ns)).symm

theorem zeros (t : Tab D) (hash : H = extend D ∅ t)
    (secret : C → SecretKey) (b : C) (key_eq : secret b = sk) (p : P) :
    deepAtPlace p (compute secret p) b t = Physical.siteZeros G locator p := by
  have eq : U (sampled (secret b) (restriction t)) (restriction t) = G.Q.Z := by
    rw [key_eq,a.quarter]
    exact recover a keep cover t hash
  funext i
  let pair := locator (widen (packed p)) (siteIndex p i)
  exact Prod.ext (congrFun eq pair.1) (congrFun eq pair.2)

#print axioms seed_congr
#print axioms restrict_packet
#print axioms recover
#print axioms zeros
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
