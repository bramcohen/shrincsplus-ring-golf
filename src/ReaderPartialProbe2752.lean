import Uniform2754TransportBottomDriverProbe

/-! A partial middle probe charges only eligible steps.
See PhysicalMenu2752.md, Direct finite-sum transcription. -/
namespace Uniform2754.Menu.Transport.Probe
open Finset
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

theorem reuseFiber {A B : Type} (s : Finset A) (f : A → Finset B)
    (u v : A → Prop) [DecidablePred u] [DecidablePred v]
    {p : Σ _ : A, B} (hp : p ∈ (s.filter u).sigma f) (hv : v p.1) :
    p ∈ (s.filter v).sigma f := by
  rw [mem_sigma, mem_filter] at hp ⊢
  exact ⟨⟨hp.1.1, hv⟩, hp.2⟩

#print axioms reuseFiber

theorem partial_average (small : ∀ i, (E i).card ≤ 24)
    (stable : StableAt E r) :
    (∑ x ∈ (box E).filter (wins r), weight E x) ≤
      (∑ y ∈ (box E).filter (fun y => r y ≠ none), weight E y) * ceiling := by
  have hc : 0 ≤ ceiling := div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le
  by_cases ex : ((box E).filter (wins r)).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ex, sum_empty]
    exact mul_nonneg (sum_nonneg fun y _ => positive E small y) hc
  obtain ⟨z,hz⟩ := ex
  obtain ⟨i,_⟩ := (mem_filter.mp hz).2
  let q : Query D := fun x => (r x).getD (i,z i)
  let starts := ((box E).filter (wins r)).sigma (fun x => allowed E (q x).1)
  have replay (p : Pair D) (hp : p ∈ starts) :
      edit q p ∈ box E ∧ r (edit q p) ≠ none ∧
      (⟨Function.update (edit q p) (q (edit q p)).1 (q (edit q p)).2,
        edit q p (q (edit q p)).1⟩ : Pair D) = p := by
    have fiber := hp
    unfold starts at hp
    rw [mem_sigma, mem_filter] at hp
    obtain ⟨⟨hx,j,hj⟩,_⟩ := hp
    have hq : q p.1 = (j,p.1 j) := by simp [q,hj]
    have valid : edit q p ∈ box E := by
      have hhit : hit q p.1 := by simp [hit,hq]
      exact legal E q (p := p) (reuseFiber (box E) (fun x => allowed E (q x).1)
        (wins r) (hit q) (p := p) fiber hhit)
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
