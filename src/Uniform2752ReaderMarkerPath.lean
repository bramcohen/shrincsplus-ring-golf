import Uniform2752ReaderMarkerSchedule

/-! Feed the walk comparison and the actual serviced counts to the
population estimate. Only a usable extension needs walk data. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open _root_.Alias29.Contest
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2000

structure WalkData (sz : Sizes) (K V P : Type) (N : ℕ) where
  pg : Programs sz
  sk : SecretKey
  hash : Hash
  service : Service sz (K × Coord)
  tree : Raw sz Bool
  labels : K × Coord → Label
  md : MData V
  hid : History sz → V → Prop
  place : Query → P
  schedule : Schedule N

variable {sz : Sizes} {K V P : Type} {N : ℕ}

namespace WalkData

variable (d : WalkData sz K V P N)

def slots := serviced d.service d.tree d.labels d.md d.hid d.place d.schedule

def stars := starCount d.service d.tree d.labels True N

def middle := middleCount d.service d.tree d.labels d.md d.hid True N

def Before (a : P) (r : Sign) : Prop :=
  d.schedule.active r ∧
  OnlyMiddle d.pg d.sk d.hash d.service d.tree d.labels d.md d.hid d.place a
    (d.schedule.start r + 3115008) ∧
  RealBlock d.pg d.sk d.hash d.service d.tree (d.schedule.start r)

theorem paid {a : P} {r : Sign} (h : d.Before a r) :
    d.slots.Hit a ∨ d.slots.reached r :=
  serviced_charge d.pg d.sk d.hash d.service d.tree d.labels d.md d.hid d.place
    d.schedule h.1 h.2.1 h.2.2

end WalkData

namespace Machine

variable {Z S Q A : Type} [Fintype Z] [Fintype P]
    (m : Machine Z S Q A P) {T : P → Type} (proj : ∀ p, Z → T p)
    (deleted : P → Q → Prop) (supports : P → Z → Prop)

theorem walk_total (live : Z → Prop) (d : ∀ z, live z → WalkData sz K V P N)
    (star mid : Z → ℚ) (ε : ℚ)
    (size : (Fintype.card {z // ¬ live z} : ℚ) = ε * Fintype.card Z)
    (h : m.Transfer proj deleted supports)
    (before : ∀ z hz p w n k, supports p w → proj p w = proj p z →
      m.Avoid w (deleted p) n → m.stamp (m.run w n) = some (k,p) →
      (∀ i ≤ n, m.run w i = m.run z i) → (d z hz).Before p k.1)
    (stars : ∀ z hz, (d z hz).stars ≤ star z)
    (middle : ∀ z hz, (d z hz).middle ≤ mid z)
    (nn : ∀ z, ¬ live z → 0 ≤ star z ∧ 0 ≤ mid z) :
    119808 * (∑ z, ∑ p, ind (Witness proj supports p (proj p z))) ≤
      (∑ z, star z) + 119808 * (∑ z, mid z) +
      3115008 * 2^40 * ε * (Fintype.card Z : ℚ) := by
  refine m.marker_total proj deleted supports live (fun z hz => (d z hz).slots)
    star mid ε size h ?_ ?_ ?_ nn
  · intro z hz p w n k hw eq safe tag pre
    exact (d z hz).paid (before z hz p w n k hw eq safe tag pre)
  · intro z hz
    let a := d z hz
    exact (star_count a.service a.tree a.labels N True.intro).le.trans (stars z hz)
  · intro z hz
    let a := d z hz
    exact (middle_count a.service a.tree a.labels a.md a.hid a.place N True.intro).le.trans
      (middle z hz)

end Machine
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
