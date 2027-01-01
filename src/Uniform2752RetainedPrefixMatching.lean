import Uniform2752RetainedPrefixOwners
import Uniform2752LargeSweepReachable

/-! RetainedContact2752 §4. Use the common transition costs on the
tape side. Only after projecting the records to labels do we split
costs between basic choices and last-record excesses. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {X S L : Type} [Fintype S] [Fintype L]

/-- A finite envelope to expose the raw transition sum. The actual
estimate uses the basic and excess charges of the matching. -/
def raw (v : Contact S L X) : Layer S L (fun _ => True) where
  next := v.next
  weight := v.cost
  nn s _ := v.hc s
  advance _ _ _ _ := trivial
  price := ∑ s, ∑ l, v.cost s l
  nonneg := sum_nonneg fun s _ => sum_nonneg fun l _ => v.hc s l
  localSum s _ := single_le_sum
    (f := fun u => ∑ l, v.cost u l) (fun u _ => sum_nonneg fun l _ => v.hc u l) (mem_univ s)

theorem raw_sum (vs : List (Contact S L X)) (s : S) :
    suffix (vs.map raw) s = assignments vs s := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,suffix,assignments]
    simp only [raw,ih]

variable {I : Type} {q u n : ℕ} [Fintype X] [DecidableEq X]

theorem record_matching (hw : u ≤ 2049) (width : 2 ≤ u) (o : Fin u) (B : Finset (Fin q))
    (tape : I → Fin q → Tape45 u) (v : Fin n → Records S (Fin q) X)
    (s : S) (A : Finset X) (D : Finset I)
    (same : ∀ i ∈ D, ∀ l, (tape i l).1 = o ↔ l ∈ B)
    (trace : follows (tapeLaw hw o B) tape (((List.ofFn v).map Records.contact).map raw)
      s (initial o B) D)
    (ok : Donor.reachable (List.ofFn v) s A) :
    (D.card : ℚ) / Fintype.card (Fin q → Tape45 u) ≤
      share u q B.card * matchTotal (fun i => (v i).contact) A := by
  have h := records hw o B tape width _ s trivial D same trace
  rw [raw_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (records_matching v s A ok)
    (by unfold share; positivity))

#print axioms record_matching
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
