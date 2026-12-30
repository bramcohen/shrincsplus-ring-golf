import Uniform2752LargeFirstOrders
import Alias29ContactsMasks

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Witness

variable {L : Type} [Fintype L] [DecidableEq L]

def covers (give : L → Fin 4 → Prop) (C : Finset L) {n : ℕ} (g : Fin n → L) :=
  Function.Injective g ∧ (∀ j, g j ∉ C) ∧ (∀ j, ∃ i, give (g j) i) ∧
    ∀ i, (∃ l ∈ C, give l i) ∨ ∃ j, give (g j) i

omit [Fintype L] in
theorem select (give : L → Fin 4 → Prop) (C : Finset L)
    (all : ∀ i, ∃ l, give l i) :
    ∃ S : Finset L, S.card < 5 ∧ ∀ g : Fin S.card → L, Function.Injective g →
      univ.image g = S → covers give C g := by
  choose w h using all
  let S := univ.image w \ C
  have small : S.card ≤ 4 := by
    calc
      _ ≤ (univ.image w).card := card_le_card sdiff_subset
      _ ≤ (univ : Finset (Fin 4)).card := card_image_le
      _ = 4 := by simp
  refine ⟨S,by omega,?_⟩
  intro g inj eq
  refine ⟨inj,?_,?_,?_⟩
  · intro j
    have hj : g j ∈ S := by rw [← eq]; exact mem_image_of_mem g (mem_univ j)
    exact (mem_sdiff.mp hj).2
  · intro j
    have hj : g j ∈ S := by rw [← eq]; exact mem_image_of_mem g (mem_univ j)
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_sdiff.mp hj).1
    exact ⟨i,by rw [← hi]; exact h i⟩
  · intro i
    by_cases hc : w i ∈ C
    · exact Or.inl ⟨w i,hc,h i⟩
    · have hw : w i ∈ S := mem_sdiff.mpr ⟨mem_image_of_mem w (mem_univ i),hc⟩
      rw [← eq] at hw
      obtain ⟨j,_,hj⟩ := mem_image.mp hw
      exact Or.inr ⟨j,by rw [hj];exact h i⟩

def quote (p : (n : Fin 5) → (Fin n.val → L) → ℚ) (n : Fin 5) :=
  (∑ g, p n g) / (n.val.factorial : ℚ)

theorem charge (give : L → Fin 4 → Prop) (C : Finset L)
    (p : (n : Fin 5) → (Fin n.val → L) → ℚ) (hp : ∀ n g, 0 ≤ p n g)
    (paid : ∀ n g, covers give C g → 1 ≤ p n g) :
    (if ∀ i, ∃ l, give l i then (1 : ℚ) else 0) ≤ ∑ n, quote p n := by
  have pos (n : Fin 5) (_ : n ∈ univ) : 0 ≤ quote p n :=
    div_nonneg (sum_nonneg fun g _ => hp n g) (by positivity)
  split
  · next all =>
    obtain ⟨S,hs,cover⟩ := select give C all
    let n : Fin 5 := ⟨S.card,hs⟩
    refine le_trans ?_ (single_le_sum pos (mem_univ n))
    exact Ordering.cancel S S.card rfl (p n) (hp n) 1 fun g inj eq =>
      paid n g (cover g inj eq)
  · exact sum_nonneg pos

end Witness

namespace Witness
open Contacts Contacts.Masks

def offsets : Finset ℤ := {512,513,1024,1025,1536,1537}

theorem offset {a b : End} {i : Fin 4} (away : a.x ≠ b.x) (g : supplies a b i) :
    ((a.x.val : ℤ) - b.x.val) % 2049 ∈ offsets := by
  have aff : Affects a b := by
    unfold supplies at g
    split at g
    · exact Or.inr (Or.inl g)
    split at g
    · exact Or.inr (Or.inr (Or.inl g))
    rcases g with r|x
    · exact Or.inl r
    · exact Or.inr (Or.inr (Or.inr ⟨_,x⟩))
  obtain ⟨d,vals,h⟩ := touchSupport (affectsTouch aff)
  have lo : a.x.val < 2049 := a.x.isLt
  have hi : b.x.val < 2049 := b.x.isLt
  have ne : a.x.val ≠ b.x.val := fun eq => away (Fin.ext eq)
  unfold Geometry.same at h
  simp only [offsets,mem_insert,mem_singleton]
  omega

variable {M : Type} [Fintype M] [DecidableEq M]

def home (a : M → End) (b : End) := univ.filter fun l => (a l).x = b.x

theorem guard_bound (a : M → End) (b : End)
    (p : (n : Fin 5) → (Fin n.val → M) → ℚ) (hp : ∀ n g, 0 ≤ p n g)
    (paid : ∀ n g, covers (fun l => supplies (a l) b) (home a b) g →
      (∀ j, (((a (g j)).x.val : ℤ) - b.x.val) % 2049 ∈ offsets) → 1 ≤ p n g) :
    ind (Guard a b) ≤ ∑ n, quote p n := by
  rw [ind,splitGuard]
  refine le_trans (le_of_eq ?_) (charge (fun l => supplies (a l) b) (home a b) p hp ?_)
  · exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  intro n g cov
  apply paid n g cov
  intro j
  obtain ⟨i,hi⟩ := cov.2.2.1 j
  exact offset (fun e => cov.2.1 j (mem_filter.mpr ⟨mem_univ _,e⟩)) hi

end Witness

#print axioms Witness.charge
#print axioms Witness.guard_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
