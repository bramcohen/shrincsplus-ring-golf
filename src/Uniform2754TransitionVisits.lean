import Uniform2754TransitionCompose
namespace Uniform2754.Transition
open Short2755.Primary.RootGame.Alias29.Reentry
open BlockCut BlockCut.Correction Finset
open _root_.Uniform2754.Block
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def options (U : Mask) (incoming : Prop) : Finset Mask :=
  U.powerset.filter fun A => incoming → A ≠ univ

theorem optionsNe (U : Mask) (p : Prop) : (options U p).Nonempty := by
  refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
  intro _ h
  have a : (0 : Fin 4) ∈ (∅ : Mask) := by rw [h]; simp
  simp at a

def charge (U : Mask) (incoming : Prop) (f : Mask → ℚ) :=
  (options U incoming).sup' (optionsNe U incoming) f

variable {H : Type} [Fintype H] (r : H → Run)

def uncovered := misses univ (fun i : Fin 4 => ∃ h, automatic ((r h).atSlot i))
def started := ∃ h j, r h = Run.initial j

theorem visitsBound (tag : H → Fin 4 → ℕ) (x : Fin 4 → ℕ)
    (same : ∀ h, total x ≤ total (tag h)) (f : Mask → ℚ) :
    f (misses univ (exactAt r tag x)) ≤ charge (uncovered r) (started r) f := by
  apply le_sup' (s := options (uncovered r) (started r))
  apply mem_filter.mpr
  constructor
  · apply mem_powerset.mpr
    intro i hi
    simp only [uncovered,misses,mem_filter,mem_univ,true_and]
    intro e
    obtain ⟨h,a⟩ := e
    exact (mem_filter.mp hi).2 ⟨h,Or.inl a⟩
  · rintro ⟨h,j,e⟩ all
    obtain ⟨i,hit⟩ := initialHit r tag x h j e (same h)
    exact (allMiss _).mp all i (mem_univ _) hit

theorem visitsWeighted {Ω : Type} (S : Finset Ω) (weight : Ω → ℚ)
    (runs : Ω → H → Run) (tags : Ω → H → Fin 4 → ℕ) (x : Ω → Fin 4 → ℕ)
    (same : ∀ z ∈ S, ∀ h, total (x z) ≤ total (tags z h))
    (nn : ∀ z ∈ S, 0 ≤ weight z) (f : ℕ → Mask → ℚ) :
    ∑ z ∈ S, weight z * f (survivors (runs z)) (misses univ (exactAt (runs z) (tags z) (x z))) ≤
      ∑ z ∈ S, weight z * charge (uncovered (runs z)) (started (runs z)) (f (survivors (runs z))) := by
  exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
    (visitsBound _ _ _ (same z hz) _) (nn z hz)

-- Enumerate all ordinary path types. The fresh role uses exactly one send option.
def centeredMenu : List Run := (List.range 5).map Run.initial
def arrivalMenu : List Run := (List.range 4).flatMap fun i =>
  [.visit i,.send i] ++ ((List.range 5).filter fun j => i < j).map (Run.joins i)

def bucket (a : Run) := (a.atom 1).visit + (a.atom 1).stay
def mass (menu : List Run) (j : ℕ) :=
  ((menu.filter fun a => bucket a = j).map fun a => (a.atom 1).copies).sum

theorem centerMass : (List.range 6).map (mass centeredMenu) = [8,4,2,1,0,1] := by
  decide +kernel
theorem arrivalMass : (List.range 6).map (mass arrivalMenu) = [16,24,28,30,64,30] := by
  decide +kernel

theorem bucketHit (a : Run) (ok : a.valid) (i : Fin 4) :
    automatic (a.atSlot i) ↔ bucket a = i.val := by
  cases a <;> simp only [automatic,Run.atSlot,bucket,Run.atom,Run.streak,Run.valid] at *
  all_goals try split_ifs
  all_goals simp <;> omega

#print axioms visitsWeighted
#print axioms bucketHit
#print axioms centerMass
#print axioms arrivalMass
end
end Uniform2754.Transition
