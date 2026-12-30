import Uniform2754RimArithmeticDefABClosed2752
import Mathlib.Data.List.Sort

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedAB
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def abCollect (z : CenterAtom) : List CenterAtom → List CenterAtom
  | [] => [z]
  | w::L =>
    if z.1 = w.1 ∧ z.2.1 = w.2.1 then (w.1,w.2.1,z.2.2+w.2.2)::L
    else z::w::L

def centerOrder (z w : CenterAtom) := decide (z.1*2048+z.2.1 ≤ w.1*2048+w.2.1)

def abMerge : ℕ → List CenterAtom → List CenterAtom → List CenterAtom
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, z::l, w::r =>
    if centerOrder z w then z :: abMerge n l (w::r) else w :: abMerge n (z::l) r

theorem abMerge_perm (n : ℕ) (l r : List CenterAtom) :
    (abMerge n l r).Perm (l ++ r) := by
  induction n generalizing l r with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases l with
    | nil => simp [abMerge]
    | cons z l =>
      cases r with
      | nil => simp [abMerge]
      | cons w r =>
        rw [abMerge]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons w).trans (List.perm_middle.symm)

def abSort : ℕ → List CenterAtom → List CenterAtom
  | 0, L => L
  | n+1, L =>
    let k := L.length / 2
    abMerge 315 (abSort n (L.take k)) (abSort n (L.drop k))

theorem abSort_perm (n : ℕ) (L : List CenterAtom) : (abSort n L).Perm L := by
  induction n generalizing L with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [abSort]
    exact (abMerge_perm _ _ _).trans
      (((ih _).append (ih _)).trans (List.Perm.of_eq (List.take_append_drop _ _)))

def abCompact (L : List CenterAtom) : List CenterAtom :=
  (abSort 9 L).foldr abCollect []

theorem abCompact_eq (L : List CenterAtom) (g : ℕ → ℕ → ℕ) :
    ((abCompact L).map fun z => z.2.2 * g z.1 z.2.1).sum =
    (L.map fun z => z.2.2 * g z.1 z.2.1).sum := by
  let F := fun z : CenterAtom => z.2.2 * g z.1 z.2.1
  have e (z : CenterAtom) (xs : List CenterAtom) :
      ((abCollect z xs).map F).sum = F z + (xs.map F).sum := by
    cases xs with
    | nil => rfl
    | cons w xs =>
      rw [abCollect]
      split
      · rename_i p
        simp only [F,List.map_cons,List.sum_cons,p.1,p.2,add_mul,add_assoc]
      · rfl
  have r (xs : List CenterAtom) : ((xs.foldr abCollect []).map F).sum = (xs.map F).sum := by
    induction xs with
    | nil => rfl
    | cons z xs ih => rw [List.foldr_cons,e,ih,List.map_cons,List.sum_cons]
  unfold abCompact
  rw [r]
  exact ((abSort_perm 9 L).map F).sum_eq

def abCompressed : List Bool → List CenterAtom := fun bits => abCompact (abLookup bits)

theorem abCompressed_compact (bits : List Bool) :
    abCompressed bits = abCompact (abLookup bits) := rfl

theorem abCompressed_eq (p : List Bool) (g : ℕ → ℕ → ℕ) :
    ((abCompressed p).map fun z => z.2.2 * g z.1 z.2.1).sum =
    ((abLookup p).map fun z => z.2.2 * g z.1 z.2.1).sum := by
  rw [abCompressed_compact,abCompact_eq]

#print axioms abMerge_perm
#print axioms abSort_perm
#print axioms abCompact_eq
#print axioms abCompressed_compact
#print axioms abCompressed_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedAB
