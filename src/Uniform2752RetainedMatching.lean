import Uniform2752RetainedSweep
import Uniform2752RetainedNonhead

/-! RetainedContact2752 §§3–6. Freeze a matching before assigning
labels. Gather all compatible terms for that matching, then apply
the root sweep once and retain the sink product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local
open Finset Contacts.RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {S L : Type} [Fintype L] {ok : S → Prop}

/-- A fixed tail includes the special case of a single prescribed
bit with numerator 1024. A nonhead uses its own last-record tests. -/
inductive Charge (L : Type) [Fintype L] (f : L → ℚ) (p : ℚ) : Prop
  | head (tail : L) (wrong : ∀ l, l ≠ tail → f l = 0) (right : f tail ≤ p)
  | openSite (u e s z D : ℕ) (g : Bool) (h : Eligible L u e s z D g f)
      (pos : 0 < Fintype.card L) (hz : z < 2049) (hs : s ≤ 45) (hg : g = true → s = 44)
      (paid : nonhead u (Fintype.card L) e s D g ≤ p)

def layer (next : S → L → S) (f : S → L → ℚ) (p : ℚ) (p0 : 0 ≤ p)
    (nn : ∀ s, ok s → ∀ l, 0 ≤ f s l)
    (move : ∀ s, ok s → ∀ l, f s l ≠ 0 → ok (next s l))
    (check : ∀ s, ok s → Charge L (f s) p) : Layer S L ok where
  next := next
  weight := f
  nn := nn
  advance := move
  price := p
  nonneg := p0
  localSum s hs := by
    cases check s hs with
    | head tail wrong right =>
      rw [sum_eq_single tail]
      · exact right
      · exact fun l _ h => wrong l h
      · simp
    | openSite _ _ _ _ _ _ h pos hz ht hg paid =>
      exact (h.bound pos hz ht hg).trans paid

variable {ι ρ A : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype A]

def ofMatching (c : HistoryCost) (β H : ℚ)
    (M : Model ι ρ) (I : Finset ρ) (b : ι → ℚ)
    (matchOf : A → ρ → Conf ι) (valid : ∀ a, M.ok I (matchOf a))
    (coeff : A → ℚ) (nn : ∀ a, 0 ≤ coeff a)
    (steps : A → List (Layer S L ok)) (init : A → S) (start : ∀ a, ok (init a))
    (scale fees sinks : ℚ) (scale0 : 0 ≤ scale) (fees0 : 0 ≤ fees)
    (localPrice : ∀ m, M.ok I m →
      ∑ a with matchOf a = m, coeff a * ((steps a).map Layer.price).prod ≤
        scale * M.weight I b m)
    (roots : M.total I b ≤ fees * sinks)
    (paid : fees * (scale * sinks) = c.tape β H) : Schedule c β H where
  S := S
  L := L
  ok := ok
  M := A
  coeff := coeff
  nn := nn
  list := steps
  init := init
  start := start
  fee := fun _ => fees
  mass := fun i => if i = 0 then scale * M.total I b else scale * sinks
  n := 1
  nnFee _ _ := fees0
  initial := by
    have map : ∀ a ∈ univ, matchOf a ∈ univ.filter (M.ok I) :=
      fun a _ => mem_filter.mpr ⟨mem_univ _,valid a⟩
    simp only [if_true,Model.total,mul_sum]
    rw [← sum_fiberwise_of_maps_to map]
    exact sum_le_sum fun m hm => localPrice m (mem_filter.mp hm).2
  eliminate i hi := by
    have eq : i = 0 := by omega
    subst i
    simp only [if_true,Nat.zero_add,one_ne_zero,if_false]
    exact (mul_le_mul_of_nonneg_left roots scale0).trans_eq (by ring)
  tariff := by simpa using paid

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local
