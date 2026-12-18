import Uniform2754OutsideTripleInteriorApply
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 23000

variable {n : ℕ} {k : Fin 3} {j : ℕ} {r : Ticket} {W : Bucket n → ℚ}

def centers (k : Fin 3) (j : ℕ) (a : Bucket n) :=
  fun (i : Fin n) (u : Fin 10) => (Event.path k (a i)).site (j+1+u.val)

def screened (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n) :=
  ∃ b, rest j k n b r ∧ centers k j b = centers k j a

private def pull (f : Bucket n → Bucket n) (W : Bucket n → ℚ) (a : Bucket n) :=
  ∑ x, if f x = a then W x else 0

private theorem pullMass (f : Bucket n → Bucket n) (P : Bucket n → Prop) :
    mass (pull f W) P = mass W (P ∘ f) := by
  unfold mass pull
  have eq (a) : (if P a then ∑ x, if f x = a then W x else 0 else 0) =
      ∑ x, if f x = a then (if P a then W x else 0) else 0 := by
    by_cases h : P a <;> simp [h]
  simp_rw [eq]
  rw [sum_comm]
  simp

/-- The capped mass is valid for the entire cylinder of marker sites.
The representative may fail all the earlier tests. -/
theorem projectedBill {rate : ℕ → Token → ℚ} (P : InteriorBudget k j r W rate)
    (T : InteriorTable n rate) (hj : j ≤ 34) (hn : n ≤ 28) (nn : ∀ a, 0 ≤ W a) :
    mass W (screened k j r) ≤ T.price 0 0 0 * P.C [] := by
  let f (a : Bucket n) := if h : screened k j r a then Classical.choose h else a
  have eq (a : Bucket n) : centers k j (f a) = centers k j a := by
    unfold f
    split
    · rename_i h
      exact (Classical.choose_spec h).2
    rfl
  have back (a : Bucket n) : screened k j r a ↔ rest j k n (f a) r := by
    refine ⟨fun h => ?_,fun h => ⟨f a,h,eq a⟩⟩
    unfold f
    rw [dif_pos h]
    exact (Classical.choose_spec h).1
  have req {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
      realizes k j r L ∘ f = realizes k j r L := by
    have tok : ∀ x ∈ L, x.1 ∈ tokens := by
      induction ok with
      | start => simp
      | add _ _ he ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · exact he
        exact ih _ h
    funext a
    apply propext
    unfold comp realizes
    exact forall_congr' fun x => forall_congr' fun hx => by
      have lo := ((mem_tokens _).mp (tok x hx)).1
      have e : (Event.path k (f a x.2)).site (j+1+x.1.1) =
          (Event.path k (a x.2)).site (j+1+x.1.1) := congrFun (congrFun (eq a) x.2) ⟨_,lo⟩
      simp only [At,e]
  let Q : InteriorBudget k j r (pull f W) rate :=
    { C := P.C
      base := by
        intro S L ok
        rw [pullMass,req ok]
        exact P.base ok
      row := fun ok => P.row ok }
  have h := interiorBill Q T hj hn (fun _ => sum_nonneg fun _ _ => ite_nonneg (nn _) le_rfl)
  rw [pullMass] at h
  have e : screened k j r = (fun a => rest j k n a r) ∘ f := funext fun a => propext (back a)
  rw [e]
  exact h

#print axioms projectedBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
