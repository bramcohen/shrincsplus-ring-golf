import Uniform2752InteriorJointFieldWords

/-! JointCellFields2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
abbrev Bags := List Atom × List Atom
def recordWords (s : Nat) (p : Bags) :=
  (encode s p.1, encode s p.2, weight p.1 + weight p.2)

private theorem liftFold {α β γ : Type} (r : α → β) (l : List γ) (a : α)
    (f : β → γ → β) (g : α → γ → α)
    (step : ∀ x y, f (r x) y = r (g x y)) :
    l.foldl f (r a) = r (l.foldl g a) := by
  induction l generalizing a with
  | nil => rfl
  | cons y ys ih => rw [List.foldl_cons,List.foldl_cons,step,ih]

def unpacked (K : Consts) (C : CoreIn) (rows : List (List Weight)) (c h : Nat)
    (V : Weight → List Nat) : Bags :=
  let forced := if C.force ≠ 0 then 1 else 0
  let active := if C.sites.any (· ≠ 0) then K.small else 1
  (List.range active).foldl
    (fun a m =>
      if h ≤ m + c + forced ∧ m + c + forced ≤ h + C.hi then
        let tag := if C.lo = 0 ∨ h + C.lo < m + c + forced then 1 else 0
        (rows.getD m []).foldl
          (fun a w =>
            let z := times w.2.2 (lanes (V w))
            if tag = 0 then (a.1 ++ z,a.2) else (a.1,a.2 ++ z)) a
      else a) ([],[])

def LookupWords (K : Consts) (C : CoreIn) (c h : Nat) (V : Weight → List Nat) :=
  ∀ w : Weight, (C.tabs.getD w.1 []).get c h w.2.1 =
    (encode K.field (lanes (V w)),weight (lanes (V w)))

theorem cellWords (K : Consts) (C : CoreIn) (rows : List (List Weight)) (c h : Nat)
    (V : Weight → List Nat) (ok : LookupWords K C c h V) :
    cell K C rows c h = recordWords K.field (unpacked K C rows c h V) := by
  unfold cell unpacked
  dsimp only
  apply liftFold (recordWords K.field) _ (([],[]) : Bags)
  intro x m
  have same {p : Prop} [Decidable p] {a b : Nat × Nat × Nat} {u v : Bags}
      (hu : a = recordWords K.field u) (hv : b = recordWords K.field v) :
      (if p then a else b) = recordWords K.field (if p then u else v) := by
    split <;> assumption
  apply same _ rfl
  apply liftFold (recordWords K.field)
  intro y w
  rw [ok w]
  apply same <;> simp only [recordWords,encodeAdd,weightAdd,encodeTimes,weightTimes] <;>
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem foldPackingSum {α : Type} (xs : List α) (a : Nat × Nat × Nat)
    (step : Nat × Nat × Nat → α → Nat × Nat × Nat) (addend : α → Nat)
    (record : ∀ t x, (step t x).2.2 = t.2.2 + addend x) :
    (xs.foldl step a).2.2 = a.2.2 + (xs.map addend).sum := by
  have fold := List.foldl_hom (fun x : Nat × Nat × Nat => x.2.2)
    (l := xs) (init := a) (g₁ := step) (g₂ := fun sum x => sum + addend x)
    (fun t x => (record t x).symm)
  rw [← fold, ← List.foldl_map]
  have sum := List.foldl_assoc (op := Nat.add) (l := xs.map addend) (a₁ := a.2.2) (a₂ := 0)
  simpa only [Nat.add_zero, ← List.sum_eq_foldl_nat] using sum

/-- The packing guard sums one scalar increment per selected weight,
independently of which tag receives the packed fields. -/
theorem cell_packingSum (K : Consts) (C : CoreIn) (rows : List (List Weight)) (c h : Nat) :
    let f := if C.force ≠ 0 then 1 else 0
    let active := if C.sites.any (· ≠ 0) then K.small else 1
    (cell K C rows c h).2.2 =
      ((List.range active).map fun m =>
        if h ≤ m + c + f ∧ m + c + f ≤ h + C.hi then
          ((rows.getD m []).map fun w =>
            w.2.2 * ((C.tabs.getD w.1 []).get c h w.2.1).2).sum
        else 0).sum := by
  dsimp only [cell]
  refine (foldPackingSum _ _ _ _ ?_).trans (Nat.zero_add _)
  intro a m
  split
  · exact foldPackingSum _ _ _ _ (fun u w => by split <;> rfl)
  · exact (Nat.add_zero _).symm

#print axioms cell_packingSum

private theorem fieldsOf (K : Consts) (xs : List Atom) (b : weight xs < 2^K.field) :
    fields K (encode K.field xs) = tab (coeffAt xs) := by
  unfold fields tab
  apply List.map_congr_left
  intro i _
  exact readMass xs K.field 0 0 i b

theorem cellFields (K : Consts) (C : CoreIn) (rows : List (List Weight)) (c h : Nat)
    (V : Weight → List Nat) (ok : LookupWords K C c h V)
    (bound : (cell K C rows c h).2.2 < 2^K.field) :
    fields K (cell K C rows c h).1 = tab (coeffAt (unpacked K C rows c h V).1) ∧
    fields K (cell K C rows c h).2.1 = tab (coeffAt (unpacked K C rows c h V).2) := by
  rw [cellWords K C rows c h V ok] at bound ⊢
  simp only [recordWords] at bound ⊢
  exact ⟨fieldsOf K _ (by omega), fieldsOf K _ (by omega)⟩
#print axioms cellWords
#print axioms cellFields
end Uniform2752InteriorBandCore.Exact
