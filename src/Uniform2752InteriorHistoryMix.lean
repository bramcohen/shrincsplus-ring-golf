import Uniform2752InteriorHistoryNear

/-! Each alternative receives contributions from every admissible
age before the change code is forgotten. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law.Near
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Uniform2752InteriorBandFirstTerms

theorem normalize_list {X : Type} (l : List X) (w : X → ℚ) (u : X → ℕ)
    (price : ∀ a ∈ l, w a = (u a : ℚ) / 128) :
    (l.map w).sum = ((l.map u).sum : ℚ) / 128 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    rw [price a (by simp),ih (fun x hx => price x (by simp [hx]))]

theorem plain_sum (v : ℕ) (xs : List ℕ) (len : xs.length ≤ 6) :
    (v : ℚ) + (xs.zipIdx.map (fun a => (a.1 : ℚ) * (1 / 2^(a.2+2)))).sum =
      (unchanged v xs : ℚ) / 128 := by
  unfold unchanged
  rw [Nat.cast_add,add_div,Nat.cast_mul]
  congr 1
  · push_cast; ring
  · refine normalize_list _ _ _ ?_
    rintro ⟨x,i⟩ mem
    have hi : xs[i]? = some x := by simpa [List.mem_zipIdx_iff_getElem?] using mem
    have lt : i < xs.length := (List.getElem?_eq_some_iff.mp hi).choose
    dsimp only
    rw [endpoint_units i (by omega),Nat.cast_mul,Nat.cast_pow]
    push_cast
    ring

theorem released_sum (xs : List ℕ) (i : ℕ) (hi : i ≤ 5) :
    (xs.zipIdx.map (fun a => if i ≤ a.2 then (a.1 : ℚ) * (1 / 2^(i+1)) else 0)).sum =
      (released xs i : ℚ) / 128 := by
  refine normalize_list _ _ (fun a : ℕ × ℕ => if i ≤ a.2 then a.1 * 2^(6-i) else 0) ?_
  intro a _
  split
  · rw [free_units i hi]
    push_cast
    ring
  · simp

theorem forced_sum (xs : List ℕ) (i : ℕ) (hi : i ≤ 5) :
    (xs.getD i 0 : ℚ) * (1 / 2^(i+2)) = (compulsory xs i : ℚ) / 128 := by
  rw [endpoint_units i hi,compulsory]
  push_cast
  ring

#print axioms normalize_list
#print axioms plain_sum
#print axioms released_sum
#print axioms forced_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law.Near
