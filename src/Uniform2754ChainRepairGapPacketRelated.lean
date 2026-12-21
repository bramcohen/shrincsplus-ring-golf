import Uniform2754ChainRepairGapPacketTape

namespace Uniform2754.Packet.Tape
variable {α β : Type}

inductive Aligned (P : α → β → Prop) : List α → List β → Prop where
  | nil : Aligned P [] []
  | cons {a b s t} : P a b → Aligned P s t → Aligned P (a::s) (b::t)

abbrev Across (P : α → β → Prop) := Aligned (Aligned (Aligned P))

variable {P : α → β → Prop} {a : α} {b : β} {s : List α} {t : List β}
  {m : Rows α} {n : Rows β}

theorem Aligned.length (h : Aligned P s t) : s.length = t.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Aligned.take (h : Aligned P s t) (e : P a b) (i : Nat) :
    P (takeAt a s i) (takeAt b t i) := by
  induction h generalizing i with
  | nil => simpa [takeAt] using e
  | cons q _ ih =>
    cases i with
    | zero => exact q
    | succ j => exact ih j

theorem read_rel (h : Across P m n) (e : P a b) (i : Nat) :
    P (read a m i) (read b n i) :=
  ((h.take .nil (i/256)).take .nil (i/16%16)).take e (i%16)

theorem push_rel (h : Across P m n) (e : P a b) : Across P (push a m) (push b n) := by
  cases h with
  | nil => exact .cons (.cons (.cons e .nil) .nil) .nil
  | cons row tail =>
    cases row with
    | nil => exact .cons (.cons (.cons e .nil) .nil) tail
    | cons head rest =>
      simp only [push,head.length,rest.length]
      split
      · exact .cons (.cons (.cons e head) rest) tail
      split
      · exact .cons (.cons (.cons e .nil) (.cons head rest)) tail
      · exact .cons (.cons (.cons e .nil) .nil) (.cons (.cons head rest) tail)

structure Preserves (P : α → β → Prop) (u : Ops α) (v : Ops β) : Prop where
  zero : P u.zero v.zero
  one : P u.one v.one
  step : ∀ {x y a b}, P x y → P a b → ∀ j, P (u.step x a j) (v.step y b j)

namespace Preserves
variable {u : Ops α} {v : Ops β}

theorem block (pr : Preserves P u v) (k code : Nat) (h : Across P m n) :
    Across P (batch u k code m) (batch v k code n) := by
  induction k generalizing code m n with
  | zero => exact h
  | succ k ih =>
    rw [batch,batch]
    apply ih
    apply push_rel h
    apply pr.step
    · split
      · exact pr.zero
      · exact read_rel h pr.zero _
    · split
      · exact pr.one
      · exact read_rel h pr.zero _

theorem execute (pr : Preserves P u v) (c : Cut) (h : Aligned P s t) :
    Aligned P (run u c s) (run v c t) := by
  have seed (m : Rows α) (n : Rows β) (e : Across P m n) :
      Across P (s.foldl (fun m x => push x m) m) (t.foldl (fun m x => push x m) n) := by
    induction h generalizing m n with
    | nil => exact e
    | cons z _ ih => exact ih _ _ (push_rel e z)
  have blocks (xs : List (Nat × Nat)) (m : Rows α) (n : Rows β) (e : Across P m n) :
      Across P (xs.foldl (fun m z => batch u z.1 z.2 m) m)
        (xs.foldl (fun m z => batch v z.1 z.2 m) n) := by
    induction xs generalizing m n with
    | nil => exact e
    | cons z _ ih => exact ih _ _ (pr.block z.1 z.2 e)
  have out (xs : List Nat) (m : Rows α) (n : Rows β) (e : Across P m n) :
      Aligned P (xs.map (read u.zero m)) (xs.map (read v.zero n)) := by
    induction xs with
    | nil => exact .nil
    | cons z _ ih => exact .cons (read_rel e pr.zero z) ih
  exact out _ _ _ (blocks c.blocks _ _ (seed [] [] .nil))

#print axioms execute
end Preserves
end Uniform2754.Packet.Tape
