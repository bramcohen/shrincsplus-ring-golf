import Uniform2754IncompleteSampleDates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {k : Fin 3} {n i : ℕ} {x : Ticket} {b : Bucket n}

namespace Plan
variable (P : Plan k i x b) {y : Bucket n}

theorem replayWin (hy : history P.box y) {u : Fin i} {a : Fin n} {c : Bool}
    (sel : P.action u = .inl (a,c)) : wins k x y u.val (a,c) := by
  have win := P.actionWin sel
  have l := P.keeps (s:=u.val+1) (a:=a)
    ⟨by omega,Or.inr (Or.inl ⟨u,c,rfl,sel⟩)⟩
  obtain ⟨sites,ranks⟩ := P.kept hy (by omega : 0 < P.stop a)
  cases c
  case true => exact (sites _ l).trans win
  simp only [wins,Bool.false_eq_true,if_false] at win ⊢
  have eq := sites _ l
  rw [Path.follows, Path.follows, sites u.val (by omega)] at eq
  have dirs := stepChoice eq
  unfold Sibling
  rw [sites u.val (by omega),dirs,ranks _ u.isLt.le]
  exact win

theorem replayPair (hy : history P.box y) {u : Fin i} {f : Bool → Fin n}
    (sel : P.action u = .inr f) (c : Bool) :
    (Event.path k (y (f c))).site (u.val+1) ≠ Sibling (Event.path k x) u.val ∧
    Pair ((Event.path k (y (f c))).site (u.val+1)) (step (Sibling (Event.path k x) u.val) c) := by
  obtain ⟨miss,rfl⟩ := P.actionPair sel
  have l := P.keeps (s:=u.val+2) (a:=P.pick u.val c)
    ⟨by omega,Or.inr (Or.inr ⟨u,P.pick u.val,c,rfl,sel,rfl⟩)⟩
  rw [(P.kept hy (by omega : 0 < P.stop (P.pick u.val c))).1 _ (by omega)]
  exact ⟨fun h => miss (Or.inl ⟨_,h⟩),P.pair _ u.isLt miss c⟩

#print axioms replayWin
#print axioms replayPair
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
