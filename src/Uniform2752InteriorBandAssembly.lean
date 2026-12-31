import Uniform2752InteriorBandSchedule

/-! Interface between the schedule proof and the natural-number
certificates. Both use the predecessor from the same selected plan. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold.Bands

abbrev Kernel := Fin 3 → ℕ → Case → ℕ → ℕ
abbrev Schedule := Fin 3 → (q : ℕ) → Case → Bucket q → Ticket → ℚ

def previous (k : Fin 3) (q : ℕ) (c : Case) := prev q (selected k q c.1 c.2.2) c.2.1

def kernelCost (f : Kernel) (k : Fin 3) (q : ℕ) (c : Case) : ℚ :=
  (f k q c (previous k q c) : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200)

def Sound (f : Kernel) (sched : Schedule) : Prop :=
  ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
    avg (fun a => avg (sched k q c a)) ≤ kernelCost f k q c

theorem sound_of_paths {I : Fin 3 → ℕ → Type}
    (p : ∀ k q, PathsAt (I k q) k q) (f : Kernel)
    (price : ∀ k q, Case → I k q → ℚ)
    (cost : ∀ k q, 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
      ∀ x ∈ (p k q).members selected c, avg (fun a => avg ((p k q).mass x a)) ≤ price k q c x)
    (bill : ∀ k q, 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
      ∑ x ∈ (p k q).members selected c, price k q c x ≤ kernelCost f k q c) :
    Sound f (fun k q => (p k q).sched selected) :=
  fun k q lo hi c hc => (p k q).compare selected c (price k q c)
    (cost k q lo hi c hc) (bill k q lo hi c hc)

#print axioms sound_of_paths
end InteriorFold.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry
