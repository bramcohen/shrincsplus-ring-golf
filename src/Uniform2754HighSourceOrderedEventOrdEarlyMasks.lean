import Uniform2754HighSourceOrderedEventOrdEarlyFrames

/-! A partial environment leaves unmentioned variables free. Both
binary branches must pass when their common variable is free, and
a ternary variable additionally needs its third branch. -/
namespace Uniform2754.EarlyReplay
open Table Digit

inductive Mask where
  | any
  | binary
  | fixed (b : Bool)

namespace Mask

def allows : Mask → Digit → Prop
  | any, _ => True
  | binary, d => d ≠ high
  | fixed b, d => d = digit b

def safe (s : Nat) (m : Nat → Mask) : Table → Bool
  | val n => n == s
  | node i a b c =>
    match m i with
    | any => safe s m a && safe s m b && safe s m c
    | binary => safe s m a && safe s m b
    | fixed false => safe s m a
    | fixed true => safe s m b

theorem read_safe {s : Nat} {m : Nat → Mask} {u : Env} {a : Table}
    (hm : ∀ j, allows (m j) (u j)) (ha : safe s m a) : read u a = s := by
  induction a with
  | val n => exact beq_iff_eq.mp ha
  | node i a b c ihA ihB ihC =>
    have hi := hm i
    rw [safe] at ha
    rw [Table.read]
    cases h : m i with
    | any =>
      rw [h] at ha
      simp only [Bool.and_eq_true] at ha
      cases u i
      · exact ihA ha.1.1
      · exact ihB ha.1.2
      exact ihC ha.2
    | binary =>
      rw [h] at ha hi
      simp only [Bool.and_eq_true] at ha
      cases he : u i
      · exact ihA ha.1
      · exact ihB ha.2
      exact False.elim (hi he)
    | fixed d =>
      rw [h] at ha hi
      rw [show u i = digit d from hi]
      cases d
      · exact ihA ha
      exact ihB ha

end Mask
namespace Guard

theorem unit_of_read {u : Env} {gs : List Guard} {s : ℕ} (hs : 0 < s)
    (h : ∀ g ∈ gs, read u (g.factor s) = s) : normalized s u (gs.map (factor s)) = 1 := by
  induction gs with
  | nil => simp [normalized]
  | cons g gs ih =>
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold normalized at ht ⊢
    rw [List.map_cons,List.map_cons,List.prod_cons,h g (List.mem_cons_self ..),
      div_self (by positivity),ht,one_mul]

#print axioms Mask.read_safe
end Guard
end Uniform2754.EarlyReplay
