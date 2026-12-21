import Uniform2754ChainRepairGapPacketSweep

namespace Uniform2754.Packet.Sweep
open Tape
variable {α β : Type} {P : α → β → Prop} {u : Ops α} {v : Ops β}
    {f : Nat → α} {g : Nat → β} {a : Grid}

theorem first {x : α} {y : β} {s : List α} {t : List β}
    (h : Aligned P s t) (e : P x y) : P (s.headD x) (t.headD y) := by
  cases h with
  | nil => exact e
  | cons q _ => exact q

theorem value_rel (pr : Preserves P u v) {s : List (List α)} {t : List (List β)}
    (h : Aligned (Aligned P) s t) {p : α} {q : β} (hp : P p q) (r i : Nat) :
    P (value a u r s p i) (value a v r t q i) := by
  unfold value
  apply pr.step hp
  split <;> split
  all_goals first | exact pr.zero | skip
  all_goals split
  all_goals first | exact pr.one | exact (h.take .nil _).take pr.zero _

theorem line_rel (pr : Preserves P u v) {s : List (List α)} {t : List (List β)}
    (h : Aligned (Aligned P) s t) {r : Nat} (e : P (f r) (g r)) (i : Nat) :
    Aligned P (line a u f r s i) (line a v g r t i) := by
  induction i with
  | zero => exact .cons e .nil
  | succ i ih => exact .cons (value_rel pr h (first ih pr.zero) _ _) ih

theorem table_rel (pr : Preserves P u v) (init : ∀ r < a.stop, P (f r) (g r))
    (n : Nat) (hn : n ≤ a.stop) :
    Aligned (Aligned P) (table a u f n) (table a v g n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have prev := ih (by omega)
    exact .cons (line_rel pr prev (init (a.stop-(n+1)) (by omega)) _) prev

theorem root_rel (pr : Preserves P u v) (init : ∀ r < a.stop, P (f r) (g r)) :
    P (root a u f) (root a v g) :=
  first (first (table_rel pr init a.stop (Nat.le_refl _)) .nil) pr.zero

#print axioms root_rel
end Uniform2754.Packet.Sweep
