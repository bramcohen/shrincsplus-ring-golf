import Uniform2752ReaderPhysicalCells
import Uniform2752ReaderGated

/-! ReaderPlacementDesign2752 §3. The history tests are functions of
entries, including the ticket of each individual issue. The placement
data supply the local selection and distinctness facts for the examined
lists and the physical equality on live chain operands. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame DigTab)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.ReaderService
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
set_option exponentiation.threshold 550
attribute [local irreducible] frame

structure Data (sz : Sizes) (V : Type) where
  active : P → Prop
  dummy : V
  rawQ : QData
  rawM : MData V
  rawR : RData
  rawU : UData (enlarged sz)
  domain : UpperSet
  releases : List (Entry sz) → Loc → Bool
  hidden : List (Entry sz) → V → Prop
  available : List (Entry sz) → Query → Bool
  selected : VarSel (middleData active dummy rawM)
  fixedIn : FixedIn (middleData active dummy rawM)
  different : ValOut (middleData active dummy rawM)
  unique : UniqueM (middleData active dummy rawM)
  live : PhysLive (upperData domain rawU)

namespace Data
variable {sz : Sizes} {V : Type} (d : Data sz V)

def Q := quarters d.rawQ
def M := middleData d.active d.dummy d.rawM
def R := recordedData d.Q d.M d.rawR
def U : UData (enlarged sz) :=
  {upperData d.domain d.rawU with uavail := fun es => d.available (es.map unpackEntry)}
def avail (es : History (enlarged sz)) := d.releases (es.map unpackEntry)
def hid (es : History (enlarged sz)) := d.hidden (es.map unpackEntry)

theorem physical : PhysLive d.U := d.live

def gates := fams4 (K := Empty) d.U d.R d.Q d.avail d.M d.hid d.selected d.fixedIn
  d.different d.unique d.physical

theorem disjoint : FamDisj d.gates :=
  fams4_disj d.U d.R d.Q d.avail d.M d.hid d.selected d.fixedIn d.different d.unique d.physical
    (separate d.active d.rawQ d.dummy d.rawM)
    (no_decode d.Q d.M d.rawR) (no_ring d.domain d.rawU)
    (apart d.Q d.M d.rawR d.domain d.rawU)

theorem outside_low {q : Query} (h : frame q ≠ none ∨ q = padding) :
    q.2.toNat % 256 = 3 ∨ q.2.toNat % 256 = 255 := by
  rcases h with h | rfl
  · left
    have t : Alias29.Shortage.qLow q = 3 := by
      by_contra he
      exact h (Alias29.Shortage.Replay.plain he)
    rw [qLow_eq] at t
    have m : q.2.toNat % 65536 % 256 = q.2.toNat % 256 := Nat.mod_mod_of_dvd _ (by norm_num)
    omega
  · exact Or.inr padQ_low

theorem clear : Gated.Clear d.gates := by
  intro q h
  have e := outside_low h
  apply gate_none_low d.U d.R d.Q d.avail d.M d.hid d.selected d.fixedIn d.different d.unique d.physical
  · omega
  · intro m
    have b := recorded_low d.Q d.M d.rawR q m
    omega
  · intro m
    have b := upper_low d.domain d.rawU q m
    omega

theorem entry_roundtrip (t : List (Entry sz)) :
    (t.map Gated.pack).map unpackEntry = t := by
  rw [List.map_map]
  have h : (unpackEntry (sz := sz)) ∘ Gated.pack = id := by
    funext e
    cases e <;> simp [Function.comp, Gated.pack, unpackEntry, decode_encode]
  rw [h, List.map_id]

theorem tests (o : Message → Lookup) (es : History sz) :
    d.avail (es.map (ReaderService.record o)) = d.releases (es.map (annotate o)) ∧
    d.hid (es.map (ReaderService.record o)) = d.hidden (es.map (annotate o)) ∧
    d.U.uavail (es.map (ReaderService.record o)) = d.available (es.map (annotate o)) := by
  simp only [avail, hid, U, unpack_record, and_self]

end Data
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
