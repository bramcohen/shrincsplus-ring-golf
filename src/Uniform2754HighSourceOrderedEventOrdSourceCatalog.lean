import Uniform2754HighSourceOrderedEventOrdSourceReuse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

structure Catalog where
  width : Nat
  clock : Clock
  family : Nat → Family
  label : Nat → Nat
  row : Nat → Assignment

namespace Catalog
variable (a : Catalog) {charges : Nat} (plans : Plans charges)

def chosen (n : Nat) := a.family (a.label n)

def failure (n : Nat) :=
  if a.label n < a.width then (a.chosen n).defects a.clock plans (a.row n) else 1

def tally (lo len : Nat) := acc (fun i => a.failure plans (lo+i)) len

theorem selected {lo len : Nat} (h : a.tally plans lo len = 0)
    (n : Nat) (hl : lo ≤ n) (hu : n < lo+len) :
    a.label n < a.width ∧ (a.chosen n).defects a.clock plans (a.row n) = 0 := by
  unfold tally at h
  have he := acc_zero h (show n-lo < len by omega)
  rw [Nat.add_sub_of_le hl] at he
  unfold failure at he
  split at he
  · exact ⟨by assumption,he⟩
  contradiction

theorem accepted {lo len : Nat} (h : a.tally plans lo len = 0)
    (n : Nat) (hl : lo ≤ n) (hu : n < lo+len)
    {t : Clock} (ht : a.clock.Same t) {f : Bill.Fields}
    (hf : (a.chosen n).Fits t f) (hm : (a.chosen n).m ≤ 8)
    (hj : ∀ d < 4, t.column d < 26) :
    (a.row n).failures t f plans = 0 :=
  Family.reuse (a.selected plans h n hl hu).2 ht hf hm hj

#print axioms accepted
end Catalog
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
