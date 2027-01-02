import Uniform2754TransportBottomDriverParse
import Uniform2754TransportBottomDriverProbe
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
section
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

variable {K S : Type} (w : Layout K) (E : K × Coord → Finset Label)
    (released : K × Coord → Bool)

theorem candidate_private (f : Field) (v : Label) (p : (K × Coord) × Label)
    (h : w.candidate E released f v = some p) : released p.1 = false := by
  unfold candidate at h
  split at h
  · contradiction
  split at h
  · rename_i he
    cases h
    exact he.1
  contradiction

theorem private_operand (n : ℕ) (p : (K × Coord) × Label)
    (h : w.firstOperand E released n = some p) : released p.1 = false := by
  unfold firstOperand at h
  generalize RequestView.parse n = t at h
  cases t with
  | unary pos j i d x => exact w.candidate_private E released (.step pos j i d) x p h
  | half s i l r =>
    rw [classify] at h
    cases e : w.candidate E released (.child s i false) l with
    | none =>
      rw [e] at h
      exact w.candidate_private E released (.child s i true) r p h
    | some q =>
      rw [e] at h
      have eq : q = p := Option.some.inj h
      subst p
      exact w.candidate_private E released _ _ _ e
  | _ => contradiction

/-- One action after arbitrary partial disclosures. Its behavior must remain
unchanged when a coordinate it has not yet received is replaced. -/
structure Action (D : Type) where
  view : (D → Label) → (D → Bool) × ℕ
  respects : ∀ x i, (view x).1 i = false → ∀ y, (∀ j, j ≠ i → x j = y j) → view y = view x

namespace Action
def miss (v : Label) : Label := if v = (0,0) then (0,1) else (0,0)
theorem miss_ne (v : Label) : v ≠ miss v := by
  unfold miss
  split
  · subst v; decide +kernel
  · assumption

variable (d : K × Coord) (act : Action (K × Coord))
def query : Probe.Query (K × Coord) := fun x =>
  (w.firstOperand E (act.view x).1 (act.view x).2).getD (d,miss (x d))

theorem hit_iff (x : K × Coord → Label) :
    Probe.hit (query w E d act) x ↔
      ∃ j, w.firstOperand E (act.view x).1 (act.view x).2 = some (j,x j) := by
  unfold Probe.hit query
  cases h : w.firstOperand E (act.view x).1 (act.view x).2 with
  | none => simp [miss_ne]
  | some p =>
    rcases p with ⟨j,v⟩
    simp [eq_comm]

theorem blind [Fintype K] [DecidableEq K] : Probe.Blind E (query w E d act) := by
  intro x _ hit y _ same
  obtain ⟨i,h⟩ := (hit_iff w E d act x).mp hit
  have hr := w.private_operand E (act.view x).1 _ _ h
  have eq : query w E d act x = (i,x i) := by rw [query,h]; rfl
  rw [eq] at same ⊢
  have hv := act.respects x i hr y same
  rw [query,hv,h]
  rfl

variable [Fintype K] [DecidableEq K] (a : K → Accepted) (u : Setup K S)
    (x : K × Coord → Label)
def Clash : Prop :=
  ∃ o : Output K, examined a o ∧
    (act.view x).2 = (w.build a u).keys x (w.read o) ∧
    (w.firstMissing a u (act.view x).1 (w.read o)).isSome

theorem clash_hit (hx : x ∈ box (w.build a u).excluded) (hc : Clash w act a u x) :
    Probe.hit (query w (w.build a u).excluded d act) x := by
  obtain ⟨o,_,eq,hm⟩ := hc
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hm
  apply (hit_iff w _ d act x).mpr
  refine ⟨j,?_⟩
  rw [eq,first_eq w a u _ x hx,hj]
  rfl

#print axioms clash_hit
#print axioms blind
end Action
end
end Uniform2754.Menu.Transport.QueueSite.Layout
