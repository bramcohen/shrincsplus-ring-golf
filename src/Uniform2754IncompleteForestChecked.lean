import Uniform2754IncompleteForestCharges
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

theorem forestChecked (A : Row t) (roots : A.roots = Terminal.grid) {m c : ℕ}
    (hq : q ≤ 28)
    (price : (∃ b, (Forest.group q t L c b).Nonempty) →
      Layout.SideChoice m q L (Secondary.height t L) c (A.primary L c))
    (len : (A.forest L c).length = Secondary.height t L)
    (checks : ∀ i : Fin (A.forest L c).length,
      MarkerChecks q t L c (i.val+1) ((A.forest L c).get i)) :
    SideForest A q L c m := by
  apply levels A roots price len
  intro i v r hr req
  have top : Secondary.height t L ≤ 10 :=
    (min_le_right _ _).trans (Nat.sub_le _ _)
  have hb : i.val+1 ≤ 10 := (Nat.succ_le_of_lt i.isLt).trans (len.le.trans top)
  exact markerPrice hb hq (checks i) hr req

#print axioms forestChecked
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
