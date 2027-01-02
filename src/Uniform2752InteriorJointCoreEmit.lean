import Uniform2752InteriorJointLookupWords

/-! JointCoreEmit2752. -/
namespace Uniform2752InteriorBandCore.Exact
open Uniform2752InteriorBandMatrix
set_option autoImplicit false
theorem foldEmit {α β : Type} (xs : List α) (u v : List β)
    (step : List β → α → Option (List β)) (ok : α → Prop) (rows : α → List β)
    (spec : ∀ a x b, step a x = some b ↔ ok x ∧ b = a ++ rows x) :
    xs.foldlM step u = some v ↔ (∀ x ∈ xs, ok x) ∧ v = u ++ xs.flatMap rows := by
  induction xs generalizing u with
  | nil => simp [eq_comm]
  | cons x xs ih =>
    rw [List.foldlM_cons]
    cases e : step u x with
    | none =>
      have bad : ¬ ok x := fun h => by
        have := (spec u x _).mpr ⟨h,rfl⟩
        rw [e] at this
        contradiction
      simp [bad]
    | some a =>
      obtain ⟨good,rfl⟩ := (spec u x a).mp e
      change xs.foldlM step (u ++ rows x) = some v ↔ _
      rw [ih]
      simp [good,List.append_assoc]
#print axioms foldEmit
def activeCount (K : Consts) (C : CoreIn) :=
  if C.sites.any (· ≠ 0) then K.small else 1
def exitRange (K : Consts) (C : CoreIn) (c : Nat) :=
  List.range (min (c + (if C.force ≠ 0 then 1 else 0) + activeCount K C) (C.after+1))
def rowInputs (K : Consts) (C : CoreIn) (c : Nat) :=
  (weights K C.sites c C.force).take (activeCount K C)
def checkedCell (K : Consts) (C : CoreIn) (c h : Nat) :=
  cell K C (rowInputs K C c) c h
def coreOut (K : Consts) (C : CoreIn) (c h : Nat) : List CoreRow :=
  let t := checkedCell K C c h
  (if t.1 = 0 then [] else [(c,h,0,fields K t.1)]) ++
    (if t.2.1 = 0 then [] else [(c,h,1,fields K t.2.1)])

theorem coreSuccess (K : Consts) (C : CoreIn) (out : List CoreRow) :
    core K C = some out ↔
    (∀ c ∈ List.range C.k, ∀ h ∈ exitRange K C c,
      (checkedCell K C c h).2.2 < 2^K.field) ∧
    out = (List.range C.k).flatMap fun c =>
      (exitRange K C c).flatMap (coreOut K C c) := by
  unfold core
  dsimp only
  refine foldEmit _ [] out _ (fun c => ∀ h ∈ exitRange K C c,
    (checkedCell K C c h).2.2 < 2^K.field)
    (fun c => (exitRange K C c).flatMap (coreOut K C c)) ?_
  intro a c b
  refine foldEmit (exitRange K C c) a b _ (fun h =>
    (checkedCell K C c h).2.2 < 2^K.field) (coreOut K C c) ?_
  intro u h v
  by_cases e : (checkedCell K C c h).2.2 < 2^K.field <;>
    simp only [checkedCell,rowInputs,activeCount] at e <;>
    simp only [coreOut,checkedCell,rowInputs,activeCount,e,List.append_assoc,if_true,if_false,Option.some.injEq,true_and,false_and,reduceCtorEq]
  exact eq_comm
#print axioms coreSuccess

private theorem coreOut_row_bounds (K : Consts) (C : CoreIn) (c h : Nat)
    (r : CoreRow) (hr : r ∈ coreOut K C c h) :
    r.1 = c ∧ r.2.1 = h ∧ r.2.2.1 ≤ 1 := by
  unfold coreOut at hr
  simp only [List.mem_append] at hr
  rcases hr with first | second
  · split_ifs at first <;> simp_all
  · split_ifs at second <;> simp_all

/-- Every row returned by the guarded core fold has an in-range entering
count and exit count, and one of its two tags. A failed fold defaults to `[]`. -/
theorem core_row_bounds (K : Consts) (C : CoreIn) (r : CoreRow)
    (hr : r ∈ (core K C).getD []) :
    r.1 < C.k ∧ r.2.1 ≤ C.after ∧ r.2.2.1 ≤ 1 := by
  cases hc : core K C with
  | none => simp [hc] at hr
  | some out =>
    have rows := ((coreSuccess K C out).mp hc).2
    simp only [hc, Option.getD_some] at hr
    rw [rows] at hr
    obtain ⟨c, hc', hcr⟩ := List.mem_flatMap.mp hr
    obtain ⟨h, hh, hrow⟩ := List.mem_flatMap.mp hcr
    obtain ⟨ha, hz, ht⟩ := coreOut_row_bounds K C c h r hrow
    have ca : c < C.k := List.mem_range.mp hc'
    have zh : h ≤ C.after := by
      unfold exitRange at hh
      have bound := List.mem_range.mp hh
      omega
    simpa only [ha, hz] using
      (show c < C.k ∧ h ≤ C.after ∧ r.2.2.1 ≤ 1 from ⟨ca, zh, ht⟩)

#print axioms core_row_bounds

theorem coreVectors (K : Consts) (C : CoreIn) (out : List CoreRow)
    (R : List Raw) (eq : C.tabs = stored K.field R) (ok : core K C = some out)
    (c h : Nat) (hc : c ∈ List.range C.k) (hh : h ∈ exitRange K C c) :
    let p := unpacked K C (rowInputs K C c) c h (rawRead R c h)
    let t := checkedCell K C c h
    fields K t.1 = tab (coeffAt p.1) ∧ fields K t.2.1 = tab (coeffAt p.2) :=
  cellFields K C _ c h _ (lookupStored K C R c h eq)
    (((coreSuccess K C out).mp ok).1 c hc h hh)

#print axioms coreVectors
end Uniform2752InteriorBandCore.Exact
