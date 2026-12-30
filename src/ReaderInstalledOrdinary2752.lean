import ReaderInstalledDeep2752
import ReaderInstalledGrant2752
import ReaderInstalledMiddle2752
import Uniform2752ReaderPhysicalSchedule
import SignLogInstalledGridBackground2752

/-! Build the common reader before genuine installation. ReaderInstalledProducer2752 §4. -/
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
set_option exponentiation.threshold 2000

structure Menu (V : Type) where
  point : Point
  profile : P → Fin 3
  cap : ℕ → ℕ
  active : P → Prop
  examined : Ring → Prop
  visits : Physical.Examined V
  hidden : History CappedWriter.size → V → Prop
  recorded : Query → Prop
  keep : Query → Prop
  fixed : Query → Prop
  chainPacket : Query → Query
  operand : Query → Lab
  upperRelease : History CappedWriter.size → Query → Bool
  payload : History CappedWriter.size → Message → Option (Signature CappedWriter.size)

namespace Menu
variable {V : Type} (d : Menu V) (S : Loc → BitVec 256) (h : Hash)

def Q : QData where
  isQ := isQuarter
  zeros r := locator r.p r.site
  Z := U S h
  pnonce r := ∀ p, Physical.fits p r → d.active p → d.examined r
  W r := h (ringQuery r)

def M := middle h (d.visits.data d.active)

def rawR : RData := ⟨∅,d.recorded,h⟩
def R := Physical.recordedData (d.Q S h) (d.M h) (d.rawR h)

def rawUpper : UData CappedWriter.size where
  cells := ∅
  chain := (Physical.actualUpper d.keep).chain
  fixedP := d.fixed
  phys q := q = d.chainPacket q
  W := h
  uavail := d.upperRelease
  liveOp := d.operand
  liveLab q := d.operand (d.chainPacket q)

def upper := Physical.upperData (Physical.actualUpper d.keep) (d.rawUpper h)

theorem live : PhysLive (d.upper h) :=
  fun q _ eq => congrArg d.operand (show q = d.chainPacket q from eq)

def release := available d.point h d.profile d.cap
theorem vs : VarSel (d.M h) := varSel h _ (d.visits.variable_selection d.active)
theorem fi : FixedIn (d.M h) := fixedIn h _ (d.visits.fixed_membership d.active)
theorem vo : ValOut (d.M h) := d.visits.avoid d.active
theorem un : UniqueM (d.M h) := uniqueM h _ (d.visits.unique d.active)

def four := fams4 (K := Empty) (d.upper h) (d.R S h) (d.Q S h) (d.release h)
  (d.M h) d.hidden (d.vs h) (d.fi h) (d.vo h) (d.un h) (d.live h)

def layer : Deep CappedWriter.size Empty :=
  {base S h with
    avail := d.release h
    other := gateOther (d.four S h) h
    sign := fun es m _ => d.payload es m}

def ordinary : Ordinary CappedWriter.size Empty V where
  Δ := d.layer S h
  allSites := fun _ _ => True.intro
  Q := d.Q S h
  zavail := d.release h
  M := d.M h
  hid := d.hidden
  vs := d.vs h
  fi := d.fi h
  vo := d.vo h
  un := d.un h
  R := d.R S h
  U := d.upper h
  pl := d.live h
  rs := Physical.recorded_shape (d.Q S h) (d.M h) (d.rawR h)
  us := Physical.upper_shape (Physical.actualUpper d.keep) (d.rawUpper h)
  other := rfl
  deep := prescribed S h
  gates := tableword4 (K := Empty) (d.upper h) (d.R S h) (d.Q S h) (d.release h)
    (d.M h) d.hidden (d.vs h) (d.fi h) (d.vo h) (d.un h) (d.live h) h
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (candWord h _)

theorem disjoint : FamDisj (d.ordinary S h).families :=
  fams4_disj (K := Empty) (d.upper h) (d.R S h) (d.Q S h) (d.release h)
    (d.M h) d.hidden (d.vs h) (d.fi h) (d.vo h) (d.un h) (d.live h)
    (Physical.separate d.active (d.Q S h) d.visits.dummy (d.visits.raw d.active))
    (Physical.no_decode (d.Q S h) (d.M h) (d.rawR h))
    (Physical.no_ring (Physical.actualUpper d.keep) (d.rawUpper h))
    (Physical.apart (d.Q S h) (d.M h) (d.rawR h) (Physical.actualUpper d.keep) (d.rawUpper h))

#print axioms live
#print axioms vs
#print axioms fi
#print axioms vo
#print axioms un
#print axioms ordinary
#print axioms disjoint
end Menu
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
