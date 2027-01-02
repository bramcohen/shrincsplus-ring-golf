import ReaderMeasureFactory2752
import ReaderMeasureInstalledMiddle2752
import ReaderInstalledExpanded2752

/-! Extract the measured service fields from an actual installed row. -/
namespace Uniform2752.Reader.Prep.Measure

open ShrincsGolf
open Alias29.Shortage (Ans)
open Alias29.U2752.SignerLog (sub)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.ReaderService (Bid Entry Lookup SitePlan annotate)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (SignedRow Signing starts)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (opening)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

private def originalEvent {sz : Sizes} : Entry sz → Event sz
  | .read q w => .read q w
  | .issue m _ payload => .issue m payload

private theorem originalHistory_annotate {sz : Sizes} (o : Message → Lookup) (es : History sz) :
    (es.map (annotate o)).map (originalEvent (sz := sz)) = es := by
  rw [List.map_map]
  have erase : originalEvent ∘ annotate o = (id : Event sz → Event sz) := by
    funext e
    cases e <;> rfl
  rw [erase, List.map_id]

namespace ServiceRecord
variable {V : Type} (r : SignedRow V) (h : Hash)

def installedVisits : Visits V where
  active := r.menu.active
  middle := r.menu.visits.repliesFromInstalled r.menu.active h
  quarters := r.menu.Q r.seed h
  recorded := r.menu.rawR h
  keep := r.menu.keep
  fixed := r.menu.fixed
  reply := h
  operand := r.menu.operand
  releases es := r.menu.release h (es.map originalEvent)
  hidden es := r.menu.hidden (es.map originalEvent)
  available es := r.menu.upperRelease (es.map originalEvent)

theorem installedVisits_history (o : Message → Lookup) (es : History sub.sizes) :
    (installedVisits r h).releases (es.map (annotate o)) = r.menu.release h es ∧
    (installedVisits r h).hidden (es.map (annotate o)) = r.menu.hidden es ∧
    (installedVisits r h).available (es.map (annotate o)) = r.menu.upperRelease es := by
  simp [installedVisits, originalHistory_annotate]

def installedOpening : Message → Lookup :=
  opening (config r.signing.game) (starts r.signing.salt) (r.signing.digest r.menu h)

def installedSitePlan (bid : List (Entry sub.sizes) → Query → Bid) : SitePlan sub.sizes where
  base := r.menu.layer r.seed h
  selector := r.signing.shell.selector
  available := (installedVisits r h).releases
  payload _ _ ticket := ticket.bind fun q => (r.signing.rows q).bind fun row => row.pack q
  other _ _ w := some w
  bid := bid

theorem installedSitePlan_payload (bid : List (Entry sub.sizes) → Query → Bid)
    (off : r.signing.selector = none) (es : List (Entry sub.sizes)) (m : Message) :
    (installedSitePlan r h bid).payload es m (installedOpening r h m) =
      r.signing.reply r.menu h m := by
  rw [Signing.reply, off] <;> rfl

def fromInstalledRow {D : Finset Query} (rebase : Equiv.Perm (↥D))
    (bid : List (Entry sub.sizes) → Query → Bid)
    (complete : Column → (D → Ans) → D → Ans) : ServiceRecord D V where
  visits := installedVisits r h
  sites := installedSitePlan r h bid
  options := r.signing.digest r.menu h
  opening := installedOpening r h
  tree := r.tree
  rebase := rebase
  ordinary := complete

end ServiceRecord

namespace Factory
variable {D : Finset Query} {coin : Draw} {V : Type} (p : Policy D)
    (rows : Snapshot D coin → SignedRow V)
    (target : Snapshot D coin → Equiv.Perm (↥D))
    (bid : Snapshot D coin → List (Entry sub.sizes) → Query → Bid)
    (complete : Snapshot D coin → Column → (D → Ans) → D → Ans)

/-- Use the actual installed row recovered at each frozen snapshot.
The target permutation, bids and genuine completion use that same record. -/
def fromInstalledRows : Factory D coin V where
  policy := p
  service u := ServiceRecord.fromInstalledRow (rows u) (u.reference p.hb)
    ((u.moved p.hb).symm.trans (target u)) (bid u) (complete u)

theorem fromInstalledRows_address (u : Snapshot D coin) :
    (fromInstalledRows p rows target bid complete).address u = target u := by
  change (u.moved p.hb).trans ((u.moved p.hb).symm.trans (target u)) = target u
  apply Equiv.ext
  intro d
  simp

#print axioms ServiceRecord.installedVisits_history
#print axioms ServiceRecord.installedSitePlan_payload
#print axioms fromInstalledRows_address

end Factory
end
end Uniform2752.Reader.Prep.Measure
