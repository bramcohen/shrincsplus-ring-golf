import Uniform2754TransportBottomDriverMissing
import Uniform2754TransportBottomDriverProbe
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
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
