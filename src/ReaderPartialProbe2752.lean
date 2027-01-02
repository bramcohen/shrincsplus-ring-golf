import Uniform2754TransportBottomDriverProbe

/-! A partial middle probe charges only eligible steps.
See PhysicalMenu2752.md, Direct finite-sum transcription. -/
namespace Uniform2754.Menu.Transport.Probe
open Finset Fintype
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
set_option exponentiation.threshold 550

variable {D : Type} [Fintype D] [DecidableEq D]
  (E : D → Finset Label) (r : (D → Label) → Option (D × Label))

def StableAt : Prop :=
  ∀ x ∈ box E, ∀ j a, r x = some (j, a) →
    ∀ y ∈ box E, (∀ k, k ≠ j → x k = y k) → r y = some (j, a)

def wins (x : D → Label) : Prop := ∃ j, r x = some (j, x j)

private theorem partial_valid_update {B : Type} (a : D → Finset B) {x : D → B} {i : D} {v : B}
    (h : x ∈ piFinset a) (hv : v ∈ a i) : Function.update x i v ∈ piFinset a := by
  apply mem_piFinset.mpr
  intro j
  by_cases e : j = i
  · rw [e,Function.update_self]
    exact hv
  rw [Function.update_of_ne e]
  exact mem_piFinset.mp h j

private theorem partial_legal_aux {B : Type} (a : D → Finset B) (s : (D → B) → Prop) [DecidablePred s]
    (k : (D → B) → D) {p : Σ _ : D → B, B}
    (hp : p ∈ ((piFinset a).filter s).sigma (fun x => a (k x))) :
    Function.update p.1 (k p.1) p.2 ∈ piFinset a := by
  rw [mem_sigma,mem_filter] at hp
  exact partial_valid_update a hp.1.1 hp.2

theorem partial_average (small : ∀ i, (E i).card ≤ 24)
    (stable : StableAt E r) :
    (∑ x ∈ (box E).filter (wins r), weight E x) ≤
      (∑ y ∈ (box E).filter (fun y => r y ≠ none), weight E y) * ceiling := by
  have hc : 0 ≤ ceiling := div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le
  by_cases ex : ((box E).filter (wins r)).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ex, Finset.sum_empty]
    exact mul_nonneg (sum_nonneg fun y _ => positive E small y) hc
  obtain ⟨z,hz⟩ := ex
  obtain ⟨i,_⟩ := (mem_filter.mp hz).2
  let q : Query D := fun x => (r x).getD (i,z i)
  let starts := ((box E).filter (wins r)).sigma (fun x => allowed E (q x).1)
  have replay (p : Pair D) (hp : p ∈ starts) :
      edit q p ∈ box E ∧ r (edit q p) ≠ none ∧
      (⟨Function.update (edit q p) (q (edit q p)).1 (q (edit q p)).2,
        edit q p (q (edit q p)).1⟩ : Pair D) = p := by
    have valid : edit q p ∈ box E :=
      partial_legal_aux (allowed E) (wins r) (fun x => (q x).1) (p:=p) hp
    obtain ⟨hx,j,hj⟩ := mem_filter.mp (mem_sigma.mp hp).1
    have hq : q p.1 = (j,p.1 j) := by simp [q,hj]
    have eq := stable p.1 hx j (p.1 j) hj (edit q p) valid (by
      intro k hk
      simp [edit,hq,Function.update_of_ne hk])
    have he : q (edit q p) = (j,p.1 j) := by simp [q,eq]
    refine ⟨valid,by simp [eq],?_⟩
    rw [he]
    simp [edit,hq]
  have inj : Set.InjOn (edit q) ↑starts := by
    intro a ha b hb e
    have left := (replay a ha).2.2
    rw [e] at left
    exact left.symm.trans (replay b hb).2.2
  have sub : starts.image (edit q) ⊆ (box E).filter (fun y => r y ≠ none) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨(replay p hp).1,(replay p hp).2.1⟩
  have bound : (∑ p ∈ starts, weight E (edit q p)) ≤
      ∑ y ∈ (box E).filter (fun y => r y ≠ none), weight E y := by
    rw [← sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => positive E small x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound hc)
  unfold starts
  rw [sum_mul,sum_sigma]
  apply sum_le_sum
  intro x _
  calc
    weight E x = ∑ u ∈ allowed E (q x).1, weight E x * atom E (q x).1 u := by
      rw [← mul_sum,sum_atom E small,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro u _
      rw [transfer]
      exact mul_le_mul_of_nonneg_left (limits E small _ _).2 (positive E small _)

#print axioms partial_average
end
end Uniform2754.Menu.Transport.Probe
