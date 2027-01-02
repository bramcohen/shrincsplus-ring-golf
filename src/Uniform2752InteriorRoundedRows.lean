import Uniform2752InteriorRoundedLists

/-! Row, mixing and ceiling comparisons for JointRecur2752. -/
namespace Uniform2752InteriorBandTargets.Rounding
open Uniform2752InteriorBandValue
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

theorem ceiling (n d : Nat) : (n : ℚ) / d ≤ cdiv n d := by
  by_cases h : d = 0
  · simp [h, cdiv]
  have hd : 0 < d := Nat.pos_of_ne_zero h
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
  have e : n ≤ cdiv n d * d := by
    unfold cdiv
    have he := Nat.mod_add_div (n+d-1) d
    have hr := Nat.mod_lt (n+d-1) hd
    rw [Nat.mul_comm d] at he
    omega
  exact_mod_cast e

theorem scaledLe {l m} (h : V l m) (d : Nat) : V (qscale d l) (rounded d m) := by
  unfold qscale rounded
  refine h.maps ?_
  intro x y e
  exact ⟨(div_le_div_of_nonneg_right e.1 (Nat.cast_nonneg d)).trans (ceiling _ _),
    (div_le_div_of_nonneg_right e.2 (Nat.cast_nonneg d)).trans (ceiling _ _)⟩

theorem rowLe {l m r s} (left : V l m) (right : V r s) (row : List Entry) :
    Lane (qadvRow l r row) (advRow m s row) := by
  unfold qadvRow advRow
  refine (same row).folds (P := Lane) zero ?_
  rintro a b x y ⟨a1,a2⟩ eq
  subst y
  obtain ⟨l1,l2⟩ : Lane (qat l x.h) (at0 m x.h) := left.read x.h zero
  obtain ⟨r1,r2⟩ : Lane (qat r x.h) (at0 s x.h) := right.read x.h zero
  constructor <;> (try dsimp only) <;> push_cast <;> gcongr

theorem advanceLe {l m} (h : F l m) (op : Op) (f : Nat) :
    V (qadvance op l f) (advance op m f) := by
  have left := lookupLe h (2*f%8) (a := []) (b := []) .nil
  have right := lookupLe h ((2*f+1)%8) left
  unfold qadvance advance
  refine (same op).maps ?_
  rintro x y eq; subst y
  exact rowLe left right x

theorem mixLe {l m} (h : F l m) (c : Nat) (mix : List Nat) :
    Lane (qmixRow l c mix) (mixRow m c mix) := by
  unfold qmixRow mixRow
  refine h.folds (P := Lane) zero ?_
  intro a b x y acc e
  obtain ⟨a1,a2⟩ := acc
  obtain ⟨l1,l2⟩ : Lane (qat x.2 c) (at0 y.2 c) := e.2.read c zero
  try dsimp only
  rw [e.1]
  constructor <;> (try dsimp only) <;> push_cast <;> gcongr

theorem flagLe {l m z t} (h : F l m) (k : Z z t) (den front : Nat) (first : Bool)
    (fi : FlagIn) :
    V (qflagStep den front l z first fi).1 (flagStep den front m t first fi).1 ∧
    F (qflagStep den front l z first fi).2 (flagStep den front m t first fi).2 := by
  have a := advanceLe h fi.plain fi.f
  have u : F (z.map fun dz => (dz.1,qadvance fi.plain dz.2 fi.f))
      (t.map fun dz => (dz.1,advance fi.plain dz.2 fi.f)) :=
    k.maps fun _ _ e => ⟨e.1,advanceLe e.2 _ _⟩
  have v : F (fi.locals.map fun p => (p.1,qadvance p.2 l fi.f))
      (fi.locals.map fun p => (p.1,advance p.2 m fi.f)) := by
    refine (same fi.locals).maps ?_
    rintro x y eq; subst y
    exact ⟨rfl,advanceLe h _ _⟩
  have extra := u.join v
  cases first
  · exact ⟨scaledLe a den,extra.maps fun _ _ e => ⟨e.1,scaledLe e.2 den⟩⟩
  · have all : F ((0,qadvance fi.plain l fi.f) :: _) ((0,advance fi.plain m fi.f) :: _) :=
      .cons ⟨rfl,a⟩ extra
    refine ⟨scaledLe ?_ (den*front),.nil⟩
    refine (same fi.mix.zipIdx).maps ?_
    rintro x y eq; subst y
    exact mixLe all _ _

#print axioms ceiling
#print axioms scaledLe
#print axioms rowLe
#print axioms advanceLe
#print axioms mixLe
#print axioms flagLe

end
end Uniform2752InteriorBandTargets.Rounding
