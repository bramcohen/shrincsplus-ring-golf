import Uniform2754HighSourceOrderedEventOrdSourceSpan

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

theorem acc_zero {f : Nat → Nat} {n : Nat} (h : acc f n = 0) {i : Nat} (hi : i < n) :
    f i = 0 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [acc,Nat.add_eq_zero_iff] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|ht
    · exact ih h.1 ht
    exact ht.symm ▸ h.2

structure Rows (d k t charges start n : Nat) where
  get : Nat → Nat
  ok : ∀ i, i < n → failures (word d k t (start+i)) charges (get i) 26 = 0

def chunk {d k t charges start n words table : Nat}
    (hw : mismatch d k t start words n = 0) (hc : Span words table charges 0 n) :
    Rows d k t charges start n where
  get := field table 1274
  ok := by
    intro i hi
    unfold mismatch at hw
    have h := acc_zero hw hi
    have he : word d k t (start+i) = field words 304 i := by
      split at h
      · exact eq_of_beq ‹_›
      · contradiction
    rw [he]
    exact hc i (Nat.zero_le i) (by rw [Nat.zero_add]; exact hi)

def append {d k t charges start n m : Nat}
    (a : Rows d k t charges start n) (b : Rows d k t charges (start+n) m) :
    Rows d k t charges start (n+m) where
  get := fun i => if i < n then a.get i else b.get (i-n)
  ok := by
    intro i hi
    split
    · exact a.ok i ‹_›
    next h =>
      have hn := Nat.le_of_not_lt h
      have he : i-n < m := by omega
      have hb := b.ok (i-n) he
      rw [Nat.add_assoc,Nat.add_sub_of_le hn] at hb
      exact hb

#print axioms chunk
#print axioms append
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
