import Uniform2754HighSourceOrderedEventOrdSourceAssignment

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

namespace Assignment
variable {r : Assignment} {c : Clock} {f : Bill.Fields}
    {charges : Nat} {plans : Plans charges}

structure Pass (r : Assignment) (c : Clock) (f : Bill.Fields) (plans : Plans charges) : Prop where
  lt : ∀ i < f.m, r.pick i < f.m
  inv : ∀ i < f.m, r.back (r.pick i) = i
  ok : ∀ i < f.m, proper (r.site i) = true
  rate : ∀ i < f.m, ∀ d < 4, r.allowed c f i d = true
  miss : ∀ d < 4, f.miss d ≤ c.unpaid plans r.site f.m d

theorem pass (h : r.failures c f plans = 0) : r.Pass c f plans := by
  unfold failures at h
  have hh := Nat.add_eq_zero_iff.mp h
  have hidx (i : Nat) (hi : i < f.m) :
      (r.pick i < f.m ∧ r.back (r.pick i) = i) ∧ proper (r.site i) = true := by
    have he := (Nat.add_eq_zero_iff.mp (acc_zero hh.1 hi)).1
    split at he
    next ht => simpa only [index,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using ht
    contradiction
  refine ⟨fun i hi => (hidx i hi).1.1,fun i hi => (hidx i hi).1.2,
    fun i hi => (hidx i hi).2,?_,?_⟩
  · intro i hi d hd
    have he := acc_zero (Nat.add_eq_zero_iff.mp (acc_zero hh.1 hi)).2 hd
    split at he
    · assumption
    contradiction
  intro d hd
  have he := acc_zero hh.2 hd
  split at he
  · assumption
  contradiction

#print axioms pass
end Assignment
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
