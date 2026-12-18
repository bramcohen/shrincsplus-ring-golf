import Uniform2754TransportJoined
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550

theorem representative {I S : Type} (c : Control I S) (key : I → ℕ)
    (v : I → Option Label) (i : I) (n : ℕ) (s : S) (xs : List I)
    (h : key i ∈ xs.map key ∨ i ∈ asked c key v n s xs) :
    key i ∈ ((run c key v n s xs).2.map key) := by
  induction n generalizing s xs with
  | zero => simpa [asked,run] using h
  | succ n ih =>
    cases e : c.next s with
    | none => simpa [asked,run,e] using h
    | some j =>
      simp only [asked,e,List.mem_cons] at h
      rw [run]
      simp only [e]
      apply ih
      rcases h with hi | eq | hr
      · left
        split
        · exact hi
        · simp [hi]
      · subst j
        left
        split
        · exact (lookup_mem _ _ _).mp (by assumption)
        · simp
      · exact .inr hr

variable {K : Type} [Fintype K] [DecidableEq K] (w : Layout K)
  (t : K → Winner) (s : Schedule w t) (base : Base) (fallback : Field → Half → Label)
  (fixed : Read Half → Label)

def offer (k : K) (v : Half × Half) : Read Half :=
  .owner (w.pos k) (w.owner k) v.1 v.2

omit [DecidableEq K] in
theorem offered {k : K} {v : Half × Half} (hv : Event.offer v ∈ (t k).toAttempt.final.history) :
    w.offer k v ∈ s.reads := by
  apply s.order.mem_iff.mpr
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨k,List.mem_append_left _ (by simp),?_⟩
  exact List.mem_flatMap.mpr ⟨_,hv,List.mem_singleton.mpr rfl⟩

theorem repr_offer {k : K} {v : Half × Half} (hv : Event.offer v ∈ (t k).toAttempt.final.history) :
    let a := accepted t
    let u := s.setup base fallback fixed
    ∃ r ∈ w.domain a u, (∀ x ∈ box (w.build a u).excluded, (w.build a u).cell x r = (w.build a u).cell x (w.offer k v)) ∧
      (∀ l, output (w.hidden a) r l = some (truncate l)) := by
  intro a u
  let b := w.build a u
  let y := original b
  have hr : w.offer k v ∈ w.requests a u y := by
    rw [s.eq]
    exact w.offered t s hv
  have h := representative u.ctrl (b.keys y) (b.visible y) _ u.fuel u.start [] (Or.inr hr)
  obtain ⟨r,hm,e⟩ := List.mem_map.mp h
  have eq (x) (hx : x ∈ box b.excluded) : b.cell x r = b.cell x (w.offer k v) := by
    apply Fin.ext
    apply (packet_same (u.base y) (u.base x)
      (v:=fun f => value y (b.fields f)) (w:=fun f => value x (b.fields f)) ?_ r _).mp e
    intro f
    cases hf : b.fields f with
    | fixed => exact fun _ _ => Iff.rfl
    | marked j slot =>
      have hy := (b.clean y).mpr (admitted b)
      have hx1 := (b.clean x).mpr hx
      intro i j'
      exact unary_eq (b.marks j).a (b.marks j).hd
        (((b.marks j).ok_iff _).mp (hy j)) (((b.marks j).ok_iff _).mp (hx1 j)) (slot i) (slot j')
  have formEq := form_eq e
  cases r <;> simp only [offer,form] at formEq <;> try contradiction
  rename_i pos o l r
  have hn : ∀ j, w.addr a j ≠ Read.owner pos o l r := by
    intro j
    unfold addr
    cases chosen a j <;> simp [read]
  refine ⟨_,List.mem_toFinset.mpr ((w.ordinary_iff a _ _).mpr ⟨hm,hn⟩),eq,?_⟩
  intro l
  simp [output,hidden,not_exists.mpr hn]

theorem reveal_offer {k : K} {v : Half × Half} (hv : Event.offer v ∈ (t k).toAttempt.final.history)
    {x : K × Coord → Label} {U : Table}
    (hx : x ∈ box (w.build (accepted t) (s.setup base fallback fixed)).excluded)
    (obs : w.observes (accepted t) (s.setup base fallback fixed) x U) :
    truncate (w.reducedAt (accepted t) (s.setup base fallback fixed) x U (w.offer k v)) =
    truncate (w.reducedAt (accepted t) (s.setup base fallback fixed)
      (original (w.build (accepted t) (s.setup base fallback fixed))) U (w.offer k v)) ∧
    ∀ T y, y ∈ box (w.build (accepted t) (s.setup base fallback fixed)).excluded →
    w.observes (accepted t) (s.setup base fallback fixed) y T →
    truncate (w.reducedAt (accepted t) (s.setup base fallback fixed) x U (w.offer k v)) =
    truncate (w.reducedAt (accepted t) (s.setup base fallback fixed) y T (w.offer k v)) := by
  obtain ⟨r,hr,e,out⟩ := w.repr_offer t s base fallback fixed hv
  constructor
  · unfold reducedAt
    apply congrArg truncate
    apply congrArg label
    apply congrArg U
    apply Fin.ext
    simp only [Prefix.cell,Prefix.keys,offer,packet,Schedule.setup,build]
    have l := w.fields_eq (accepted t) fallback (.top k false)
    have m := w.fields_eq (accepted t) fallback (.top k true)
    simp only [field,src,root] at l m
    simp only [l,m,value]
  · intro T y hy other
    have l := (obs.2 r hr).trans (other.2 r hr).symm
    rw [out,out] at l
    unfold reducedAt at l
    rw [e x hx,e y hy] at l
    exact Option.some.inj l

#print axioms reveal_offer
end
end Uniform2754.Menu.Transport.QueueSite.Layout
