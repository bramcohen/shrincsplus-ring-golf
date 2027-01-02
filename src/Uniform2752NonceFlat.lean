import Uniform2752NonceProduct
import ReaderPMPhysical2752

/-! A comparison array may be exposed on the completed PM grid. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)

section
variable {Z T X : Type} [Fintype Z] [Fintype T] [Fintype X] [DecidableEq T] [DecidableEq X]
    (proj : Z → T) (read : Z → X)

def Flat : Prop :=
  ∀ t, ∃ m : ℕ, ∀ f : X → ℝ, (∑ z ∈ univ.filter (fun z => proj z = t), f (read z)) =
    m * ∑ x, f x

theorem flatOfRational (mult : T → ℕ)
    (pm : ∀ t (f : X → ℚ), (∑ z ∈ univ.filter (fun z => proj z = t), f (read z)) =
      mult t * ∑ x, f x) : Flat proj read := by
  intro t
  let s := univ.filter (fun z => proj z = t)
  have eq (x : X) : (s.filter (fun z => read z = x)).card = mult t := by
    have h := pm t (fun y => if y = x then 1 else 0)
    simp only [sum_boole,filter_eq,filter_eq',mem_univ,if_true,card_singleton,Nat.cast_one,mul_one] at h
    exact_mod_cast h
  refine ⟨mult t,?_⟩
  intro f
  change (∑ z ∈ s, f (read z)) = _
  rw [← sum_fiberwise (s := s) (g := read) (f := fun z => f (read z)),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have e : (∑ z ∈ s.filter (fun z => read z = x), f (read z)) =
      ∑ _z ∈ s.filter (fun z => read z = x), f x :=
    sum_congr rfl fun z hz => congrArg f (mem_filter.mp hz).2
  rw [e,sum_const,eq,nsmul_eq_mul]

theorem onFibres (flat : Flat proj read) (u v : Z → ℝ)
    (localBound : ∀ y, ∃ f g : X → ℝ,
      (∀ z, proj z = proj y → u z ≤ f (read z) ∧ g (read z) ≤ v z) ∧
      (∑ x, f x) ≤ ∑ x, g x) : (∑ z, u z) ≤ ∑ z, v z := by
  rw [← sum_fiberwise (s := univ) (g := proj) (f := u),
    ← sum_fiberwise (s := univ) (g := proj) (f := v)]
  refine sum_le_sum fun t _ => ?_
  by_cases ex : ∃ y, proj y = t
  · obtain ⟨y,rfl⟩ := ex
    obtain ⟨m,law⟩ := flat (proj y)
    obtain ⟨f,g,atRow,small⟩ := localBound y
    refine (sum_le_sum (fun z hz => (atRow z (mem_filter.mp hz).2).1)).trans ?_
    rw [law f]
    refine (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg m)).trans ?_
    rw [← law g]
    exact sum_le_sum fun z hz => (atRow z (mem_filter.mp hz).2).2
  · have none : univ.filter (fun z => proj z = t) = ∅ := by
      ext z
      simp [show proj z ≠ t from fun h => ex ⟨z,h⟩]
    rw [none,sum_empty,sum_empty]

#print axioms flatOfRational
#print axioms onFibres
end

variable {D : Finset Query} {J Z B K W : Type}
    [Fintype J] [Fintype Z] [Fintype B] [Fintype K] [Fintype W]
    {C : B → Type} [∀ b, Fintype (C b)] [∀ b, Nonempty (C b)]
    {R : B → K → Type} [∀ b k, Fintype (R b k)]
    (a : ∀ b k, W ≃ C b × R b k) (F : ∀ b, K → Equiv.Perm (C b))
    (ψ : ∀ b, Tab D ≃ K × C b)
    (sd : B → BitVec 128) (cover : ∀ b i, request (sd b) i ∈ D) (r : B → RawTable)
    (index : Z ≃ B × K × W)
    (slots : J ↪ Ring) (inside : ∀ j, ringQuery (slots j) ∈ D)

def saved (b : B) (f : Tab D) : B × Tab D :=
  (b,fun q => if ∃ j, ringCells slots inside j = q then 0 else f q)

theorem gridFlat :
    Flat (fun z => saved slots inside (index z).1 (destination a F ψ sd cover r index z))
      (fun z => destination a F ψ sd cover r index z ∘ ringCells slots inside) := by
  let dest := destination a F ψ sd cover r index
  let proj := fun z => saved slots inside (index z).1 (dest z)
  let read := fun z => dest z ∘ ringCells slots inside
  apply flatOfRational proj read
    (fun t => (univ.filter (fun z => proj z = t ∧ read z = 0)).card)
  intro t f
  have keep : ∀ b x y, saved slots inside b x = t →
      (∀ q, (¬ ∃ j, ringCells slots inside j = q) → y q = x q) → saved slots inside b y = t := by
    intro b x y h same
    refine Eq.trans ?_ h
    apply Prod.ext rfl
    funext q
    by_cases e : ∃ j, ringCells slots inside j = q
    · simp [saved,e]
    · simp [saved,e,same q e]
  exact grid_pm a F ψ sd cover r slots inside (fun b x => saved slots inside b x = t)
    keep index (fun z => proj z = t) read (fun _ => Iff.rfl) (fun _ _ => rfl) f

#print axioms gridFlat
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
