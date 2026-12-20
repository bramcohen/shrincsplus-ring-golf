import Uniform2754HighSourceOrderedEventOrdEarlyFrameOrder
import Uniform2754HighSourceOrderedEventOrdEarlyLocal

/-! The checked forest layout discharges all occurrence-table conditions
except the numerical price envelope. The latter is independent of flags
and tree choices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
open Finset RunChain ForestMass ForestJoint
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def inputOf (p : Gate.Node × ℕ) : Row.Input := ⟨p.1,p.2⟩

def Caps (E : Field) (k : ℕ) (as : List Ref) (ns : List (Gate.Node × ℕ)) :=
  List.Forall₂ (fun a p => E a.t a.child * k ≤ (p.2 : ℝ)) as ns

variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hh : high bit = high b) (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
  {xs : List _root_.Uniform2754.EarlyReplay.Label} {E : Field}
local notation "Q" => fullRoots path bit
local notation "W" => window path bit
local notation "L" => Arm.ordered path bit

include hp hh hb in
theorem row_match (B : Blocks Q) (w : B.Witness) {k : ℕ} {r : Receipt}
    (ha : w.1 ⊆ W) (hz : w.2.1 ∈ Arm.routes L) (hc : (Arm.outcome Q E w.1 L w.2.1).cost ≠ 0)
    (hn : Skeleton.check b xs) (hl : Skeleton.layout b xs r)
    (he : Caps E k (Ref.refs Q W 0 L) r.nodes) :
    List.Forall₂ (Row.Covers E w.1 k (B.code (B.decodeAll path xs) w))
      (Arm.forest Q W L w.2.1) (r.nodes.map inputOf) := by
  rw [Ref.forest_eq _ _ hz]
  rw [Skeleton.layout,← Ref.frame_order hp hh hb] at hl
  have aux {as : List Ref} {ns : List (Gate.Node × ℕ)}
      (he : Caps E k as ns) (hl : Skeleton.paired b xs (as.map (Ref.frame path)) ns) :
      List.Forall₂ (Row.Covers E w.1 k (B.code (B.decodeAll path xs) w))
        (as.map (Ref.read w.2.1)) (ns.map inputOf) := by
    induction he with
    | nil => exact .nil
    | @cons a z as ns h _ ih =>
      rw [List.map_cons,Skeleton.paired,Bool.and_eq_true] at hl
      exact .cons (row_link hp hh hb B w ha hz hc hn a (inputOf z) k hl.1 h) (ih hl.2)
  exact aux he hl

#print axioms row_match
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
