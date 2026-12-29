import Uniform2752InteriorBandChainsRef

/-! Read the two endpoints and least age of the encoded list
without changing the physical profile. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (firstAge1 lastAge1 lastHi least colOf)
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem left_read (xs : List Arc) (valid : ∀ x ∈ xs, x ∈ arcs) :
    firstAge1 (xs.map index) = (Profile.readKey 0 0 xs).a := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [List.map_cons,firstAge1,Profile.readKey,Profile.push,
      Uniform2752InteriorBandSieveRef.lo,Uniform2752InteriorBandSieveRef.age,
      at_index (valid x (by simp)),record]

private theorem right_read (xs : List Arc) (valid : ∀ x ∈ xs, x ∈ arcs) (r k : ℕ) :
    (match (xs.map index).getLast? with
      | none => if r = 128 then k+1 else 0
      | some j => if lastHi r (xs.map index) = 128 then
          Uniform2752InteriorBandSieveRef.age j + 1 else 0) = (Profile.readKey r k xs).z := by
  induction xs generalizing r k with
  | nil => rfl
  | cons x xs ih =>
    have hx := valid x (by simp)
    rw [Profile.readKey,Profile.push]
    change _ = (Profile.readKey (hi x) x.1.val xs).z
    rw [← ih (fun y hy => valid y (by simp [hy]))]
    cases xs with
    | nil =>
      simp [lastHi,Uniform2752InteriorBandSieveRef.hi,Uniform2752InteriorBandSieveRef.age,
        at_index hx,record]
    | cons y ys =>
      simp only [List.map_cons,List.getLast?_cons_cons,lastHi]
      rw [List.getLast?_eq_some_getLast (by simp)]

private theorem least_read (xs : List Arc) (valid : ∀ x ∈ xs, x ∈ arcs) (r k a : ℕ) (ha : a ≤ 2) :
    (xs.map index).foldl (fun m j => min m (Uniform2752InteriorBandSieveRef.age j)) a =
      min a (Profile.readKey r k xs).e := by
  induction xs generalizing r k a with
  | nil => simp [Profile.readKey,Profile.baseKey,ha]
  | cons x xs ih =>
    simp only [List.map_cons,List.foldl_cons,Profile.readKey,Profile.push]
    rw [ih (fun y hy => valid y (by simp [hy])) (hi x) x.1.val _ ((min_le_left _ _).trans ha)]
    simp [Uniform2752InteriorBandSieveRef.age,at_index (valid x (by simp)),record,min_assoc,min_comm]

theorem tags_eq {S : Finset Arc} (h : Profile.Valid S) :
    firstAge1 (encoded S) = (Profile.profile S).a ∧
    lastAge1 (encoded S) = (Profile.profile S).z ∧
    least (encoded S) = (Profile.profile S).e := by
  have valid := (h.1.enumerated h.2.1 h.2.2).valid
  have r := right_read (ordered S) valid 0 0
  have e := least_read (ordered S) valid 0 0 2 le_rfl
  have low : (Profile.profile S).e ≤ 2 := Nat.le_of_lt_succ (Profile.early S).isLt
  rw [Profile.decode h,min_eq_right low] at e
  rw [Profile.decode h] at r
  refine ⟨(left_read _ valid).trans (congrArg Profile.Key.a (Profile.decode h)),?_,e⟩
  exact r

#print axioms tags_eq
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
