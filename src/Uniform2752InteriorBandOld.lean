import Uniform2752InteriorBandAssembly
import Uniform2752InteriorBandTicks

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold.Bands

variable {ι : Type} {k : Fin 3} {q : ℕ}

/-- Specialize the verified tick sum to finite path schedules. The
physical inputs are coverage, the individual path bounds and the sum
of the prices within each band. -/
theorem joint_of_paths {I : Fin 3 → ℕ → Type}
    (p : ∀ k q, PathsAt (I k q) k q)
    (cover : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
        1 ≤ ∑ x ∈ (p k (i.val+1)).paths, (p k (i.val+1)).mass x a r)
    (price : ∀ k q, Case → I k q → ℚ)
    (cost : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ c ∈ cases selected k (i.val+1),
      ∀ x ∈ (p k (i.val+1)).members selected c,
        avg (fun a => avg ((p k (i.val+1)).mass x a)) ≤ price k (i.val+1) c x)
    (bill : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ c ∈ cases selected k (i.val+1),
      ∑ x ∈ (p k (i.val+1)).members selected c, price k (i.val+1) c x ≤
        numerator k (i.val+1) c / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200)) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 :=
  joint_of_schedules (fun k q => (p k q).sched selected)
    (fun k q c _ => (p k q).nonneg selected c)
    (fun k i hq a r hd ha =>
      (p k (i.val+1)).dom selected (by omega) a r (cover k i hq a r hd ha))
    (fun k i hq c hc => (p k (i.val+1)).compare selected c (price k (i.val+1) c)
      (cost k i hq c hc) (bill k i hq c hc))

#print axioms joint_of_paths

def Certified (f : Kernel) : Prop :=
  ∀ (k : Fin 3) (q : ℕ), 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
    f k q c (previous k q c) ≤ xOf (bandsAt k q) c

theorem Sound.hX {f : Kernel} {sched : Schedule} (hf : Sound f sched) (cert : Certified f)
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1) (c : Case)
    (hc : c ∈ cases selected k (i.val+1)) :
    avg (fun a => avg (sched k (i.val+1) c a)) ≤
      numerator k (i.val+1) c / ((16 * 2^k.val : ℚ)^(i.val+1) * 2^200) := by
  have hi : i.val + 1 ≤ 28 := by omega
  refine (hf k _ lo hi c hc).trans ?_
  unfold kernelCost numerator
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cert k _ lo hi c hc)) (by positivity)

theorem joint_of_kernel {f : Kernel} {sched : Schedule}
    (pos : ∀ k n, ∀ c ∈ cases selected k n, ∀ a r, 0 ≤ sched k n c a r)
    (dom : ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
      interiorD k (i.val+1) a r → Helpers.A k (i.val+1) a r →
        1 ≤ ∑ c ∈ cases selected k (i.val+1), sched k (i.val+1) c a r)
    (hf : Sound f sched) (cert : Certified f) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 :=
  joint_of_schedules sched pos dom (hf.hX cert)

#print axioms Sound.hX
#print axioms joint_of_kernel
end InteriorFold.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry
