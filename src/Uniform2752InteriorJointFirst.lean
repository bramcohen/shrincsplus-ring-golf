import Uniform2752InteriorJointDesc
import Uniform2752InteriorBandListCover

/-! The first-cone factor of the interior joint closure (InteriorJointClosure2752
section 2.3 step 3). The small-marker tuples of a non-triple draw pay at
least one; as ordered tuples of distinct markers they are descriptions'
`smallSeq` fields. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
open Finset Contacts Contacts.Sieve.Small Contacts.Sieve.Large
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The first-cone weight of a small-marker tuple. -/
def tupleWeight (A : Finset Arc) (c k : ℕ) (x : Fin k → Marker) : ℚ :=
  (∏ i, weight (gaps A) (x i)) / denominator c k

theorem tupleWeight_nonneg (A : Finset Arc) {c k : ℕ} (legal : k = 0 ∨ 8 * (k-1) < c)
    (x : Fin k → Marker) : 0 ≤ tupleWeight A c k x :=
  div_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (denominator_pos legal).le

variable {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {A : Finset Arc}

/-- `physical_cover` with the tuples themselves as the monomials. -/
theorem first_sum (j : ℕ) (hj : j ≤ 27)
    (joined : Joined p (46-(j+1)) (j+1) f.site) (unseen : ¬ Visited p (j+1) f.site)
    (K : ℕ → ℕ) (known : ∀ s, 1 ≤ s → s ≤ 43 → (Wave.known p s).card ≤ K s)
    (eq : covered A = covered (pool f p (j+1))) (c k : ℕ)
    (budget : c ≤ demand K (Fintype.card H) (fun h => (Sieve.resid h (gaps A)).card) -
      4 * eta (gaps A))
    (legal : k = 0 ∨ 8 * (k-1) < c) :
    1 ≤ ∑ x ∈ supported k (Sieve.Small.occupied f p (j+1)), tupleWeight A c k x := by
  let T := supported k (Sieve.Small.occupied f p (j+1))
  let mon : (Fin k → Marker) → Finset (Fin k × Marker) := fun x => univ.image fun i => (i, x i)
  have inj : Set.InjOn mon (↑T : Set (Fin k → Marker)) := by
    intro x _ y _ e
    funext i
    have hx : (i, x i) ∈ mon y := e ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩
    obtain ⟨i', _, h⟩ := mem_image.mp hx
    simp only [Prod.mk.injEq] at h
    exact h.1 ▸ h.2.symm
  let cost : Finset (Fin k × Marker) → ℚ := fun m =>
    ∑ x ∈ T.filter (fun x => mon x = m), tupleWeight A c k x
  have h := physical_cover (ι := Fin k × Marker) j hj joined unseen K known eq c budget legal
    mon (T.image mon) inj (fun x hx => mem_image_of_mem mon hx) cost
    (fun m _ => sum_nonneg fun x _ => tupleWeight_nonneg A legal x)
    (fun x hx => single_le_sum (f := fun y => tupleWeight A c k y)
      (fun y _ => tupleWeight_nonneg A legal y) (mem_filter.mpr ⟨hx, rfl⟩))
  refine h.trans (le_of_eq ?_)
  exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem mon hx) _

/-- A tuple of distinct markers as a description field. -/
def toSeq {k : ℕ} (hk : k ≤ 28) (x : Fin k → Marker) : InjTuple 28 Marker :=
  if h : Function.Injective x then ⟨⟨k, by omega⟩, ⟨x, h⟩⟩
  else ⟨⟨0, by omega⟩, ⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩

/-- The first-cone mass of a description's small sequence: the weight of
the tuple when it has length `k` and is supported, else zero. -/
def seqMass (A : Finset Arc) (c k : ℕ) (S : Finset Marker) (x : InjTuple 28 Marker) : ℚ :=
  if h : x.1.val = k then
    (if (fun i => x.2.1 (Fin.cast h.symm i)) ∈ supported k S then
      tupleWeight A c k (fun i => x.2.1 (Fin.cast h.symm i)) else 0)
  else 0

theorem seqMass_nonneg (A : Finset Arc) {c k : ℕ} (legal : k = 0 ∨ 8 * (k-1) < c)
    (S : Finset Marker) (x : InjTuple 28 Marker) : 0 ≤ seqMass A c k S x := by
  unfold seqMass
  split_ifs
  · exact tupleWeight_nonneg A legal _
  all_goals exact le_rfl

theorem seq_sum (A : Finset Arc) {c k : ℕ} (hk : k ≤ 28) (legal : k = 0 ∨ 8 * (k-1) < c)
    (S : Finset Marker) :
    ∑ x ∈ supported k S, tupleWeight A c k x ≤ ∑ x, seqMass A c k S x := by
  have injx (x) (hx : x ∈ supported k S) : Function.Injective x :=
    (ordered_distinct (mem_filter.mp hx).1).2
  have inj : Set.InjOn (toSeq hk) (↑(supported k S) : Set (Fin k → Marker)) := by
    intro x hx y hy e
    simp only [toSeq, dif_pos (injx x hx), dif_pos (injx y hy), Sigma.mk.injEq,
      heq_eq_eq, Subtype.mk.injEq, true_and] at e
    exact e
  have eq : ∑ x ∈ supported k S, tupleWeight A c k x =
      ∑ y ∈ (supported k S).image (toSeq hk), seqMass A c k S y := by
    rw [sum_image inj]
    refine sum_congr rfl fun x hx => ?_
    simp only [toSeq, dif_pos (injx x hx)]
    unfold seqMass
    rw [dif_pos rfl]
    simp only [Fin.cast_eq_self, if_pos hx]
  rw [eq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun y _ _ => seqMass_nonneg A legal S y)

#print axioms first_sum
#print axioms seq_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
