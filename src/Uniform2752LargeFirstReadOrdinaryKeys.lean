import Uniform2752LargeFirstReadAccount

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

variable {H N : Type} {h : ℕ} {t : Timeline} {c : Change} {B : Finset (ℕ × ℕ)}
  [DecidableEq H] [DecidableEq N]

local notation "X" => Board t c H (Keys B) N h

def keyOf : X → ℕ × ℕ
  | .inl (.inr (.inl i)) => i.val
  | _ => (0,0)

theorem paid_of_mem {z : X} {A : Finset (ℕ × ℕ)} (hz : z ∈ ordinary B A) :
    ∃ i : Keys B, i.val ∈ A ∧ paid i = z := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact ⟨i,(mem_filter.mp hi).2,rfl⟩

theorem keys_of_ordinary {J : Finset X} {A : Finset (ℕ × ℕ)} (sub : J ⊆ ordinary B A) :
    J.image keyOf ⊆ A ∧ Set.InjOn (keyOf : X → ℕ × ℕ) (J : Set X) := by
  constructor
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := paid_of_mem (sub hv)
    exact hi
  intro u hu v hv eq
  obtain ⟨i,_,rfl⟩ := paid_of_mem (sub hu)
  obtain ⟨l,_,rfl⟩ := paid_of_mem (sub hv)
  exact congrArg paid (Subtype.ext eq)

theorem keys_eq {A : Finset (ℕ × ℕ)} (sub : A ⊆ B) :
    (ordinary B A : Finset X).image keyOf = A := by
  refine Subset.antisymm (keys_of_ordinary (Subset.refl _)).1 ?_
  intro z hz
  let i : Keys B := ⟨z,sub hz⟩
  exact mem_image.mpr ⟨paid i,mem_image_of_mem _
    (mem_filter.mpr ⟨mem_univ i,hz⟩),rfl⟩

theorem ordinary_prod {A : Finset (ℕ × ℕ)} (sub : A ⊆ B)
    (p : X → ℚ) (P : ℕ × ℕ → ℚ) (hp : ∀ a, 0 ≤ p a)
    (bound : ∀ i : Keys B, i.val ∈ A → p (paid i) ≤ P i.val) :
    Donor.plain p (ordinary B A) ≤ ∏ z ∈ A, P z := by
  have eq : (ordinary B A : Finset X).image keyOf = A := keys_eq sub
  conv_rhs => rw [← eq, prod_image (keys_of_ordinary (Subset.refl _)).2]
  refine prod_le_prod (fun _ _ => hp _) ?_
  intro v hv
  obtain ⟨i,hi,rfl⟩ := paid_of_mem hv
  exact bound i hi

#print axioms ordinary_prod
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
