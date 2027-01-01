import ReaderMeasureRecord2752
import Uniform2752ReaderCandidates

/-! Supply all four physical families from retained site data.
ReaderMeasureSpace2752, The physical producer. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Alias29.U2752.SignerLog (sub)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2752.Reader.PlaceLayers
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2600000
attribute [local irreducible] allTrees total Bank.book

structure Visits (V : Type) where
  active : P → Prop
  middle : Physical.Examined V
  quarters : QData
  recorded : RData
  keep : Query → Prop
  fixed : Query → Prop
  reply : Query → Ans
  operand : Query → Lab
  releases : List (Entry sub.sizes) → Loc → Bool
  hidden : List (Entry sub.sizes) → V → Prop
  available : List (Entry sub.sizes) → Query → Bool

namespace Snapshot
variable {D : Finset Query} {coin : Draw} {V : Type}
    (u : Snapshot D coin) (hb : Bank.book ⊆ D) (v : Visits V)

def placed := (allSched 0).placeUpTo total (u.reference hb)

def packet (q : Query) : Query :=
  match cls q with
  | none => q
  | some k => (allSched 0).tp k (u.placed hb)

def upper : UData (enlarged sub.sizes) where
  cells := Physical.finiteCells (Physical.actualUpper v.keep).mem
    (fun q h => ((Physical.actualUpper v.keep).header q h).1)
  chain := (Physical.actualUpper v.keep).chain
  fixedP := v.fixed
  phys q := q = u.packet hb q
  W q := if (cls q).isSome then u.placed hb q else v.reply q
  uavail es := v.available (es.map unpackEntry)
  liveOp := v.operand
  liveLab q := v.operand (u.packet hb q)

def data : Physical.Data sub.sizes V where
  active := v.active
  dummy := v.middle.dummy
  rawQ := v.quarters
  rawM := v.middle.raw v.active
  rawR := v.recorded
  rawU := u.upper hb v
  domain := Physical.actualUpper v.keep
  releases := v.releases
  hidden := v.hidden
  available := v.available
  selected := v.middle.variable_selection v.active
  fixedIn := v.middle.fixed_membership v.active
  different := v.middle.avoid v.active
  unique := v.middle.unique v.active
  live q _ e := congrArg v.operand (show q = u.packet hb q from e)

theorem actual (k : ℕ) (q : Query) (h : cls q = some k) :
    (u.data hb v).U.phys q ↔ q = (allSched 0).tp k (u.placed hb) := by
  change q = u.packet hb q ↔ _
  simp only [packet,h]

#print axioms data
#print axioms actual
end Snapshot
end
end Uniform2752.Reader.Prep.Measure
