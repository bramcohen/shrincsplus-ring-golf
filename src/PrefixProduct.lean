import WordLane
namespace Short2755.Primary.Trio.Track.Block
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

variable {J K : Type} (D : Finset J) (key : ℕ → J → K) (f : ℕ → J → ℚ) (g : ℕ → ℚ) (N : ℕ)

def agreed (S : Finset J) (t : ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ u<t, key u a=key u b

def oneStepBound :=
  ∀ t<N, ∀ S ⊆ D, agreed key S t → Set.InjOn (key t) S →
    (∑ a ∈ S, f t a) ≤ g t

theorem prefixProduct (unique : ∀ S ⊆ D, agreed key S N → S.card≤1)
    (step : oneStepBound D key f g N)
    (nn : ∀ t<N, ∀ a ∈ D, 0 ≤ f t a) (cap : ∀ t<N, 0 ≤ g t)
    (n t : ℕ) (endAt : t+n=N) (S : Finset J) (sub : S ⊆ D) (preAgree : agreed key S t) :
    (∑ a ∈ S, ∏ j ∈ range n, f (t+j) a) ≤ ∏ j ∈ range n, g (t+j) := by
  induction n generalizing t S with
  | zero =>
    have b := unique S sub (by simpa only [←endAt,Nat.add_zero] using preAgree)
    simpa using b
  | succ n ih =>
    have rs : 0 ≤ ∏ j ∈ range (n+1), g (t+j) :=
      prod_nonneg fun j h => cap _ (by have := mem_range.mp h;omega)
    rcases S.eq_empty_or_nonempty with rfl | ⟨a₀,h₀⟩
    · rw [sum_empty]; exact rs
    let T := S.image (key t)
    let part := fun k => S.filter fun a => key t a=k
    have reps (k : K) (h : k ∈ T) : ∃ a ∈ part k, ∀ b ∈ part k, f t b ≤ f t a := by
      apply exists_max_image
      obtain ⟨a,b,rfl⟩ := mem_image.mp h
      exact ⟨a,mem_filter.mpr ⟨b,rfl⟩⟩
    let rep (k : K) := if h : k∈T then (reps k h).choose else a₀
    have best (k : K) (h : k∈T) : rep k ∈ part k ∧ ∀ b ∈ part k, f t b ≤ f t (rep k) := by
      rw [show rep k = _ from dif_pos h]
      exact (reps k h).choose_spec
    have eq (k : K) (h : k ∈ T) : key t (rep k)=k := (mem_filter.mp (best k h).1).2
    have below : T.image rep ⊆ S := by
      intro a h
      obtain ⟨k,m,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp (best k m).1).1
    have inj : Set.InjOn (key t) (T.image rep) := by
      intro a ha b hb h
      obtain ⟨k,u,rfl⟩ := mem_image.mp ha
      obtain ⟨l,v,rfl⟩ := mem_image.mp hb
      rw [eq _ u,eq _ v] at h
      rw [h]
    have roll : (∑ k ∈ T, f t (rep k)) ≤ g t := by
      have lim := step t (by omega) _ (below.trans sub)
        (fun _ m _ p => preAgree _ (below m) _ (below p)) inj
      rwa [sum_image (show Set.InjOn rep T from fun k u l v z =>
        (eq k u).symm.trans ((congrArg (key t) z).trans (eq l v)))] at lim
    let tail (a : J) := ∏ j ∈ range n, f (t+1+j) a
    let C := ∏ j ∈ range n, g (t+1+j)
    have cp : 0 ≤ C := prod_nonneg fun j h => cap _ (by have := mem_range.mp h;omega)
    have each (k : K) (hk : k ∈ T) :
        (∑ a ∈ part k, f t a * tail a) ≤ f t (rep k) * C := by
      have ok : part k ⊆ S := filter_subset _ _
      have suffix : agreed key (part k) (t+1) := by
        intro a ha b hb u hu
        by_cases j : u=t
        · rw [j,(mem_filter.mp ha).2,(mem_filter.mp hb).2]
        exact preAgree a (ok ha) b (ok hb) u (by omega)
      have z := ih (t+1) (by omega) _ (ok.trans sub) suffix
      apply le_trans _ (mul_le_mul_of_nonneg_left z
        (nn _ (by omega) _ (sub (ok (best k hk).1))))
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_right ((best k hk).2 a ha)
        (prod_nonneg (fun j h => nn _ (by have := mem_range.mp h; omega) _ (sub (ok ha))))
    have h := (sum_le_sum each).trans (by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right roll cp : _ ≤ g t * C)
    have id (j : ℕ) : t+(j+1)=t+1+j := by omega
    have peel (F : ℕ → ℚ) :
        (∏ j ∈ range (n+1), F (t+j)) = (∏ j ∈ range n, F (t+1+j)) * F t := by
      rw [prod_range_succ',Nat.add_zero]
      congr 1
      exact prod_congr rfl fun j _ => congrArg F (id j)
    have peelF (a : J) :
        (∏ j ∈ range (n+1), f (t+j) a) = f t a * tail a := by
      rw [mul_comm]
      exact peel (fun j => f j a)
    rw [peel g,mul_comm _ (g t)]
    simp_rw [peelF]
    rw [←sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (key t) ha)]
    exact h

#print axioms prefixProduct
end
end Short2755.Primary.Trio.Track.Block
