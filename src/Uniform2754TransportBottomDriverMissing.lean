import Uniform2754TransportBottomDriverParse
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
    (released : K × Coord → Bool)

def sourceIndex : Source (marks a) Half → Option (K × Coord)
  | .fixed _ => none
  | .marked j _ => some j

theorem index_eq (f : Field) :
    w.operandIndex f = sourceIndex a ((w.build a u).fields f) := by
  change _ = sourceIndex a (w.fields a u.fallback f)
  by_cases he : ∃ p, w.field p = f
  · obtain ⟨p,rfl⟩ := he
    rw [operandIndex_eq,fields_eq]
    cases p <;> rfl
  simp [operandIndex,fields,Function.extend,he,sourceIndex]

def unavailable (i : Half) : Source (marks a) Half → Option (K × Coord)
  | .fixed _ => none
  | .marked j slot =>
    if released j = false ∧ (slot i).val = (marks a j).a.selected then some j else none

def missing (f : Field) (i : Half) :=
  unavailable a released i ((w.build a u).fields f)

def firstMissing : Read Half → Option (K × Coord)
  | .unary p j i d x => w.missing a u released (.step p j i d) x
  | .half p i x y =>
    (w.missing a u released (.child p i false) x).or
      (w.missing a u released (.child p i true) y)
  | _ => none

private theorem rival (m : Mark) (i : ↥m.a.seen) (hi : i.val ≠ m.a.selected) :
    m.a.val m.d i.val ∈ m.excluded := by
  by_contra ne
  exact m.a.avoid m.hd ne i.property hi rfl

variable [Fintype K] [DecidableEq K] (x : K × Coord → Label)
    (hx : x ∈ box (w.build a u).excluded)

include hx in
theorem candidate_eq (f : Field) (i : Half) :
    w.candidate (w.build a u).excluded released f (w.operand a u x f i) =
      (w.missing a u released f i).map (fun j => (j,x j)) := by
  unfold candidate operand missing
  rw [index_eq w a u]
  change (match sourceIndex a (w.fields a u.fallback f) with
    | none => none
    | some j => if released j = false ∧ value x (w.fields a u.fallback f) i ∉ (marks a j).excluded
      then some (j,value x (w.fields a u.fallback f) i) else none) =
      (unavailable a released i (w.fields a u.fallback f)).map (fun j => (j,x j))
  cases w.fields a u.fallback f with
  | fixed _ => rfl
  | marked j slot =>
    have he : x j ∉ (marks a j).excluded :=
      ((marks a j).ok_iff _).mp (((w.build a u).clean x).mpr hx j)
    by_cases e : (slot i).val = (marks a j).a.selected
    · cases hr : released j <;> simp [sourceIndex,value,unary,Site.rename,unavailable,e,he,hr]
    · have hit : (marks a j).a.val (marks a j).d (slot i).val ∈ (marks a j).excluded :=
        rival _ _ e
      simp [sourceIndex,value,unary,Site.rename,e,unavailable,hit]

include hx in
theorem first_eq (r : Read Half) :
    w.firstOperand (w.build a u).excluded released ((w.build a u).keys x r) =
      (w.firstMissing a u released r).map (fun j => (j,x j)) := by
  unfold firstOperand Prefix.keys
  rw [RequestView.parse_eq]
  change w.classify _ _ (form (w.operand a u x) r) = _
  cases r with
  | unary => exact w.candidate_eq a u released x hx _ _
  | half p i l r =>
    simp only [form,classify,firstMissing,w.candidate_eq a u released x hx]
    cases w.missing a u released (.child p i false) l <;> rfl
  | _ => rfl

#print axioms first_eq
end
end Uniform2754.Menu.Transport.QueueSite.Layout
