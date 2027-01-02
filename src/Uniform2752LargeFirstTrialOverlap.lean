import Uniform2752LargeFirstTrialExit
import Uniform2752LargeFirstArrivalEdge

/-! Resolve a simultaneous arrival-parent and first-marker
request. The only possible marker is the named near endpoint. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.BoundaryFrame
open Finset Contacts Donor Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {xs : List Arc} {ys : List Marker} {q j : ℕ}
    {w : Path} {p : Tapes (Fin q)} {l : Fin q}
    (en : Enumerated xs) (pos : ∀ y ∈ ys, inside y) (i : Pick xs ys)

theorem arrival_endpoint
    (hit : (frame w j).marker p (j+1) (age xs ys i) (coordX xs ys i) l)
    (atA : (p.pos l (j+1+age xs ys i)).val = siteA w (j+1+age xs ys i)) :
    (coordX xs ys i).toNat = 2^(age xs ys i) ∧ initialZeros w j (age xs ys i+1) := by
  have hi : age xs ys i ≤ 8 := by cases i <;> simp only [age] <;> omega
  have pow : 2^(age xs ys i) ≤ 256 := Nat.pow_le_pow_right (by decide) hi
  obtain ⟨lo,up,atY⟩ := hit
  unfold Geometry.size at up
  have hx : (coordX xs ys i).toNat ≤ 2^(age xs ys i) := by
    exact_mod_cast (show ((coordX xs ys i).toNat : ℤ) ≤ 2^(age xs ys i) by omega)
  rw [← Int.toNat_of_nonneg lo] at atY
  exact arrival (by omega) hx atY atA

include pos in
theorem endpoint_index (a : Fin 6) (tag : nearTag xs = a.val+1)
    (tip : (coordX xs ys i).toNat = 2^(age xs ys i)) :
    i = .inl (tag_index en a tag).choose := by
  have eq := tag_of_hit en pos i tip
  obtain ⟨ht,hx⟩ := (tag_index en a tag).choose_spec
  have nd : xs.Nodup := by
    refine en.increasing.imp ?_
    intro a b h eq
    subst b
    exact lt_irrefl _ h.1
  cases i with
  | inl b =>
    simp only [coordX,age,Int.toNat_natCast] at tip eq
    have ageEq : (xs.get b).1.val = a.val := by omega
    rw [ageEq] at tip
    exact congrArg Sum.inl (nd.get_inj_iff.mp
      (Prod.ext (Fin.ext (ageEq.trans ht.symm)) (Fin.ext (tip.trans hx.symm))))
  | inr b =>
    simp only [age] at eq
    omega

include pos in
theorem arrival_named (a : Fin 6) (tag : nearTag xs = a.val+1)
    (hit : (frame w j).marker p (j+1) (age xs ys i) (coordX xs ys i) l)
    (atA : (p.pos l (j+1+age xs ys i)).val = siteA w (j+1+age xs ys i)) :
    i = .inl (tag_index en a tag).choose ∧ age xs ys i = a.val ∧
      initialZeros w j (a.val+1) := by
  obtain ⟨tip,run⟩ := arrival_endpoint i hit atA
  have same := tag_of_hit en pos i tip
  have he : age xs ys i = a.val := by omega
  rw [he] at run
  exact ⟨endpoint_index en pos i a tag tip,he,run⟩

#print axioms arrival_named
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.BoundaryFrame
