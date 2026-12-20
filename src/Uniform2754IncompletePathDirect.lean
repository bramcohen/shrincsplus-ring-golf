import Uniform2754IncompletePathChain
import Uniform2754OutsideTripleEdgeAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
namespace PathBill
open _root_.Uniform2754.IncompletePath
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Terminal
set_option maxHeartbeats 2500000
variable {k : Fin 3} {P : Sample n → Prop}

private theorem stripGuard (m : Past k t P) (x : Ticket) (b : Bucket n)
    (v : Bid) (w : Fin n → Bid)
    (hit : P ((fun j => putRank (b j) (w j)),putRank x v)) : P (b,x) := by
  have stay (y : Ticket) (a : Bid) :
      (putRank y a).1 = y.1 ∧ agree (used t) (putRank y a).2 y.2 := by
    simp [putRank,agree]
  exact m.ranks (putRank x v) x (fun j => putRank (b j) (w j)) b
    (stay x v).1 (fun j => (stay (b j) (w j)).1) (stay x v).2 (fun j => (stay (b j) (w j)).2) hit

theorem Past.retained (m : Past k t P) (hi : t ≤ 44) (u : Sample n)
    (v : Fresh n (46-t)) (hit : P (newDraw t u v)) : P u := by
  have z := stripGuard m (Wide.replace u.2 t v.2.2) u.1 v.2.1 v.1 hit
  have old := m.bits u.1 t le_rfl (46-t) (Wide.replace u.2 t v.2.2) (Reentry.read (Event.path k u.2) t (46-t)) z
  rw [digitsUndo k u.2 v.2.2 (by omega : t+(46-t) ≤ 46)] at old
  exact old

theorem direct (fee : tRet = (34070,65025)) : Direct k n := by
  intro t _ hi P m
  have bound : probability (joint k P) ≤ (n * _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Terminal.tariff (46-t)) * probability P :=
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Terminal.averaged
      (P:=joint k P) (Q:=P) (N:=46-t) (k:=k) (a:=t) (by omega) (fun _ z => z.2.2)
      (fun u v z => m.retained hi u v z.1)
  refine bound.trans (le_of_eq ?_)
  rw [mul_comm _ (probability P),fee]
  unfold _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Terminal.tariff val _root_.Uniform2754.IncompletePath.base Reentry.ceiling
  dsimp only
  push_cast
  ring

#print axioms direct
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
