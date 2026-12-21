import Uniform2754HighSourceOrderedEventOrdEarlyLink
import Uniform2754HighSourceOrderedEventOrdEarlySpanRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Partition
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

open ForestJoint
set_option maxRecDepth 6000
variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hh : high bit = high b) (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
  {xs : List _root_.Uniform2754.EarlyReplay.Label} {F : Field} {d : ℕ → ℚ} {s : Pin → ℝ}
  {k : ℕ} {r : Receipt} {ts : List (ℕ × ℕ)}
local notation "Q" => fullRoots path bit
local notation "W" => window path bit
local notation "L" => Arm.ordered path bit
variable {E : Field} {c : ℕ → ℚ} {raw : Pin → ℝ}

include hp hh hb in
theorem checked_window {I : Finset (Family 46)} (h0 : path 0 = 0)
    (he : ∀ t x, 0 ≤ E t x) (hef : ∀ t x, E t x ≤ F t x) (hup : ∀ t x, F t x ≤ 1)
    (hc : ∀ t, 0 ≤ c t) (hcd : ∀ t, c t ≤ d t)
    (hr : ∀ i, 0 ≤ raw i) (hrs : ∀ i, raw i ≤ s i)
    (hz : forced Q d s 46 36 ∅ ≤ 1002 / 1000)
    {a : Expr} {order : List ℕ} {ls : List (List Skeleton.Span)} (hk : 0 < k)
    (ha : _root_.Uniform2754.EarlyReplay.Label.agrees xs a)
    (hn : Skeleton.check b xs) (hcov : Skeleton.complete b xs)
    (hl : Skeleton.layout b xs r) (ht : Skeleton.guards k b xs ts r)
    (h : Skeleton.partition b xs ls r) (hcheck : r.checks k a order)
    (hcert : ∀ u, 1002 * Expr.integrate a.post a.flat u ≤ 1004 * k ^ (a.degree + 1))
    (hedge : Blocks.Caps F k (Ref.refs Q W 0 L) r.nodes)
    (hday : Rates path bit k d s h) :
    (∑ A ∈ (clusters I).filter (· ⊆ W), shared Q E 46 A * forced Q c raw 46 36 A) ≤
      2 / 1000 := by
  let B := blocks path bit h
  exact encoded_window hp h0 (Arm.ordered_perm path bit hp) B he hef hup hc hcd hr hrs
    (window_days path bit) hz (B.decodeAll path xs) (layout r) a k hk
    (named_window hp hh hb B (fun _ => rfl) ha hn hcov) order r (layout_tables r k)
    hcheck (linked hp hh hb B hn hl ht hedge (daily h hp hb hk
      (fun i => (hc i).trans (hcd i)) (fun p => (hr p).trans (hrs p)) hday)) hcert

#print axioms checked_window
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Partition
