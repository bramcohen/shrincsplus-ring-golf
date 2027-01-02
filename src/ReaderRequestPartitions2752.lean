import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card

/-! Finite sums over request fibres. See ReaderInstalledRequestFibres2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
open Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Each step may have its own partition. -/
theorem grouped_steps {W : Type} [Fintype W] (n : ℕ) (cost price : ℕ → W → ℚ)
    (groups : ℕ → Finset (Finset W))
    (splitRows : ∀ i < n, ∀ f : W → ℚ, ∑ w, f w = ∑ s ∈ groups i, ∑ w ∈ s, f w)
    (paid : ∀ i < n, ∀ s ∈ groups i, ∑ w ∈ s, cost i w ≤ ∑ w ∈ s, price i w) :
    (∑ w, ∑ i ∈ range n, cost i w) ≤ ∑ w, ∑ i ∈ range n, price i w := by
  rw [sum_comm, sum_comm (s := (univ : Finset W)) (t := range n)]
  refine sum_le_sum fun i hi => ?_
  rw [splitRows i (mem_range.mp hi) (cost i), splitRows i (mem_range.mp hi) (price i)]
  exact sum_le_sum (paid i (mem_range.mp hi))

structure Partitions {W : Type} [Fintype W] (n : ℕ) (valid : ℕ → Finset W → Prop) where
  parts : ℕ → Finset (Finset W)
  total : ∀ i < n, ∀ f : W → ℚ, ∑ w, f w = ∑ s ∈ parts i, ∑ w ∈ s, f w
  law : ∀ i < n, ∀ s ∈ parts i, valid i s

section Keys
variable {W X : Type} [Fintype W]

def keyRows (key : W → X) (k : X) : Finset W := univ.filter fun w => key w = k

theorem keyRows_total (key : W → X) (f : W → ℚ) :
    ∑ w, f w = ∑ s ∈ (univ.image key).image (keyRows key), ∑ w ∈ s, f w := by
  have inj : Set.InjOn (keyRows key) (↑(univ.image key) : Set X) := by
    intro k hk l _ eq
    obtain ⟨w, _, rfl⟩ := mem_image.mp hk
    have mem : w ∈ keyRows key (key w) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [eq] at mem
    exact (mem_filter.mp mem).2
  rw [sum_image inj]
  exact (sum_fiberwise_of_maps_to (s := univ) (t := univ.image key) (g := key)
    (fun w hw => mem_image_of_mem key hw) f).symm

/-- Only a fibre containing a hit needs a counting lemma. -/
def requestPartitions {n : ℕ} (valid : ℕ → Finset W → Prop)
    (event : ℕ → W → Prop) (key : ℕ → W → X)
    (idle : ∀ i s, (∀ w ∈ s, ¬ event i w) → valid i s)
    (active : ∀ i < n, ∀ w, event i w → valid i (keyRows (key i) (key i w))) :
    Partitions n valid where
  parts i := (univ.image (key i)).image (keyRows (key i))
  total i _ := keyRows_total (key i)
  law i hi s hs := by
    obtain ⟨k, _, rfl⟩ := mem_image.mp hs
    by_cases h : ∃ w ∈ keyRows (key i) k, event i w
    · obtain ⟨w, hw, hit⟩ := h
      have eq := (mem_filter.mp hw).2
      rw [← eq]
      exact active i hi w hit
    · exact idle i _ fun w hw hit => h ⟨w, hw, hit⟩

end Keys

#print axioms grouped_steps
#print axioms keyRows_total
#print axioms requestPartitions
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
