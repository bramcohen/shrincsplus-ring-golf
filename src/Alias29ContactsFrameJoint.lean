import Alias29ContactsFrame
import Alias29ContactsFill
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ} {g : H → Stage}

abbrev Arr (g : H → Stage) (u b : ℕ) := Σ f : Frame g, f.Pick (starts u b)
def schedule (i : Arr g u b) := i.1.emit (starts u b) i.2

theorem scheduled [DecidableEq X]
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (mark : (H → Run) → H → Bool)
    (f : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ f x z)
    (V : (H → Run) → (H → Fin (radix b)) → ℚ) (hv : ∀ r z, 0 ≤ V r z)
    (next : ∀ (r : H → Run) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j)) →
      (∀ j, History p key w (T j) (b+1) (N j) ((g j).after b (r j) (mark r j))) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, f x z ≤ (∏ j, N j) * V r z) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, f x z) ≤
    (∏ j, M j) * ∑ i : Arr g u b, ∑ z, let r := schedule i
      (∏ j, cost (g j) u b (mark r j) (r j)) * V r z := by
  let family (i : Arr g u b) (j : H) := sector p w b (S j) (schedule i j)
  have cover : ∀ x ∈ Fintype.piFinset S, ∃ i, x ∈ Fintype.piFinset (family i) := by
    intro x hx
    have e := Fintype.mem_piFinset.mp hx
    choose i hi using fun j => menuCover hu hw (hp j) hb (old j) (x j) (e j)
    obtain ⟨a,v,m⟩ := Frame.cover (u:=u) (b:=b) (g:=g) (picked i)
      (fun j => List.get_mem _ _)
    refine ⟨⟨a,v⟩,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    change x j ∈ sector p w b (S j) (a.emit (starts u b) v j)
    rw [m]
    exact hi j
  rw [mul_sum]
  refine (splitSum _ _ cover _ (fun x => sum_nonneg (fun z _ => hf x z))).trans ?_
  apply sum_le_sum
  intro i _
  let r := schedule i
  let T := family i
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro z _
  rw [←mul_assoc,←prod_mul_distrib]
  by_cases ne : ∀ j, (T j).Nonempty
  · have m : ∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j) :=
      fun _ _ hx => (mem_filter.mp hx).2
    have sub : ∀ j, T j ⊆ S j := fun _ => filter_subset ..
    have a := fun j => (advance hu hw (hp j) hb (old j) (sub j) (ne j) (m j) (mark r j)).2
    exact next r T _ sub ne m a z
  have e : Fintype.piFinset (family i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact ne (fun j => ⟨x j,Fintype.mem_piFinset.mp hx j⟩)
  rw [e,sum_empty]
  exact mul_nonneg (prod_nonneg fun j _ => mul_nonneg
    ((Nat.cast_nonneg _).trans (totalHistory hu hw (old j))) (costPos ..)) (hv _ _)

theorem replay [DecidableEq X]
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (o : Overlay b g) (detail : (H → Run) → Bool)
    (f : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ f x z)
    (V : Count → (H → Run) → (H → Fin (radix b)) → ℚ) (hv : ∀ s r z, 0 ≤ V s r z)
    (next : ∀ (r : H → Run) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j)) →
      ∀ (a : H → Stage) (o' : Overlay (b+1) a),
      (∀ j, History p key w (T j) (b+1) (N j) (a j)) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, f x z ≤ (∏ j, N j) * V o'.count r z) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, f x z) ≤
    (∏ j, M j) * ∑ i : Arr g u b, ∑ z, let r := schedule i
      coefficient u o (detail r) r * V (dest o.count (detail r) r) r z := by
  refine (scheduled hu hw hp hb old (fun r => useTag (detail r) r) f hf
    (fun r => V (dest o.count (detail r) r) r) (fun r => hv _ r) ?_).trans ?_
  · intro r T N sub ne m hist z
    have phys : ∀ j, ∃ x ∈ S j, Models (p x) w (4*b) (r j) := by
      intro j
      obtain ⟨x,hx⟩ := ne j
      exact ⟨x,sub j hx,m j x hx⟩
    have v : ∀ j, (r j).valid := by
      intro j
      obtain ⟨_,_,h⟩ := phys j
      exact h.1
    obtain ⟨a,e⟩ := nextCount o _ (legalPhysical old phys (detail r)) v
    have h := next r T N sub ne m _ a hist z
    rw [e] at h
    exact h
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (totalHistory hu hw (old j)))
  exact sum_le_sum fun i _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_right (coefficientBound hu o _ _) (hv ..)
#print axioms replay
end
end Short2755.Primary.RootGame.Alias29.Reentry
