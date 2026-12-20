import Uniform2754HighSourceOrderedEventOrdEarlyReceipt
import Uniform2754HighSourceOrderedEventOrdEarlyLayout
import Uniform2754HighSourceOrderedEventOrdEarlyWires

/-! A local layout certificate suffices for the early-window
inequality. Neither a global price estimate on witnesses nor an
injection hypothesis is required. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {path : ℕ → Site} {bit : ℕ → Bool}
  (hp : ∀ t, path (t+1) = step (path t) (bit t)) (h0 : path 0 = 0)
  {E F : Field} {b d : ℕ → ℚ} {r s : Pin → ℝ} {W : Finset Pin}
local notation "Q" => fullRoots path bit
variable {L : List Arm} (hlArm : L.Perm (Arm.arms (fullRoots path bit) (starts8 path bit)))

include hp h0 hlArm in
theorem encoded_window {I : Finset (Family 46)} (B : Blocks Q)
    (he : ∀ t x, 0 ≤ E t x) (hef : ∀ t x, E t x ≤ F t x) (hup : ∀ t x, F t x ≤ 1)
    (hb : ∀ t, 0 ≤ b t) (hbd : ∀ t, b t ≤ d t)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i)
    (hw : InDays W) (hz : forced Q d s 46 36 ∅ ≤ 1002 / 1000)
    (names : ℕ → Option B.Wire) (x : Blocks.Layout) (a : Expr) (k : ℕ) (hk : 0 < k)
    (hn : B.Names L W a names) (order : List ℕ)
    (receipt : Receipt) (ht : x.tables k = receipt.tables k)
    (hc : receipt.checks k a order)
    (hl : ∀ w, B.valid L W F d s w → B.Linked L W F d s k x w (B.code names w))
    (hcert : ∀ u, 1002 * Expr.integrate a.post a.flat u ≤ 1004 * k ^ (a.degree + 1)) :
    (∑ A ∈ (clusters I).filter (· ⊆ W), shared Q E 46 A * forced Q b r 46 36 A) ≤
      2 / 1000 := by
  refine replay_window hp h0 hlArm B he hef hup hb hbd hr hrs hw hz (B.code names) a k hk
    (fun u v _ _ => hn.recover u v) (fun w _ => hn.fits w) ?_ hcert
  exact fun w hv => Blocks.table_price hk (fun t y => (he t y).trans (hef t y))
    (fun i => (hb i).trans (hbd i)) (fun p => (hr p).trans (hrs p)) hv
    (by rw [ht]; exact Receipt.bound hc _) (hl w hv)

#print axioms encoded_window
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
