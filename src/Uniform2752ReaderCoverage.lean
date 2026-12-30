import Uniform2752ReaderActual

/-! Check the per-copy source price on the short physical walk.
Distinct earlier saved ticks pay the ordered terminals. For a mark,
only the chosen target needs a cardinality bound. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2754.Digest (Answer)
open ReaderService Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
open Finset
namespace PhysicalTag
variable {sz : ShrincsGolf.Sizes} {K : Type} {q : ℕ}
    (a : PhysicalTag sz K) (pg : Programs sz) (adv : ShrincsGolf.Adversary sz)
    (g : Game Answer) (u : ReaderAtom q)
    (c : Proposal (enlarged sz) K)

def walkViews (i : Fin (q-4)) : Snapshot (enlarged sz) K :=
  let o := opening (config g) u.1 u.2.1
  let p := (a.panel.schemaAt u.2.1 o).service (Panel.suffix u.2.2)
  let w := (p.machine (a.tree pg adv q)).run a.x i.val
  observe (session o a.panel.back w.1, w.2)

private theorem tail_at (s : ServiceTag q) (i : Fin (q-4)) :
    let d := u.2.2
    let z := (erun (config g) u.1 u.2.1 (s.player d) q (2^40) emptyCore).1
    Suffix.tailView (s.launches d (s.cleanCore g u)) i =
      revisedExt s.policy s.pg (s.channels d) {z with otherBad := false} q
        ⟨4+i.val, by omega⟩ := rfl

private theorem left_view (i : Fin (q-4)) :
    let s := a.tag pg adv q
    a.replayViews pg adv g u i = Suffix.tailView (s.launches u.2.2 (s.cleanCore g u)) i := rfl

private theorem right_view (i : Fin (q-4)) :
    let o := opening (config g) u.1 u.2.1
    let p := (a.panel.schemaAt u.2.1 o).service (Panel.suffix u.2.2)
    let w := (p.machine (a.tree pg adv q)).run a.x i.val
    observe (session o a.panel.back w.1, w.2) = a.walkViews pg adv g u i := rfl

theorem views_eq : a.replayViews pg adv g u = a.walkViews pg adv g u := by
  funext i
  exact (a.left_view pg adv g u i).trans
    ((tail_at g u (a.tag pg adv q) i).trans
      ((a.at_suffix pg adv q u.2.2 g u.1 u.2.1 i).trans (a.right_view pg adv g u i)))

def offerAt (i : Fin (q-4)) := proposed padding c (a.walkViews pg adv g u i)

def usesAt := ticksAt padding c (a.walkViews pg adv g u)

theorem covers (hq : 4 ≤ q) (hc : a.cls = fun _ => c)
    (link : ∀ i, Fin (a.usesAt pg adv g u c i - 1) → ℕ)
    (saved : ∀ i < q-4, ∀ t, link i t < i ∧ a.usesAt pg adv g u c (link i t) = 0)
    (once : ∀ i < q-4, ∀ j < q-4, ∀ t v, link i t = link j v → i = j ∧ t.val = v.val)
    (η : Prop) (T : ℚ)
    (cost : T ≤ ∑ i, (a.offerAt pg adv g u c i).rate.fee)
    (event : η → signal g ((a.tag pg adv q).terminalCore g u) ∨
      ∃ i : Fin (q-4), let b := a.offerAt pg adv g u c i
        ((univ.filter b.target).card : ℚ) ≤ 2^256 * physicalCap b.row ∧
        b.target (u.2.2 (Suffix.idx i))) :
    (η → (a.tag pg adv q).marked g u) ∧ T ≤ (a.tag pg adv q).rateSum g u := by
  have hp : PrefixBudget padding c (a.replayViews pg adv g u) := by
    rw [a.views_eq]
    exact prefix_of_links _ _ link saved once
  have eq : a.bids pg adv g u c = a.offerAt pg adv g u c := by
    funext i
    rw [bids, a.views_eq]
    rfl
  constructor
  · intro h
    rcases event h with sig | ⟨i, count, hit⟩
    · exact Or.inl sig
    · rw [← eq] at count hit
      exact a.mark_of_target pg adv g u c hq hc hp i count hit
  · rw [a.fee_eq pg adv g u c hq hc hp, eq]
    exact cost

end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
