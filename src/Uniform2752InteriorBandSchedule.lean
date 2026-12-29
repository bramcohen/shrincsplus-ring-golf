import Uniform2752InteriorBandPartition
import Uniform2752InteriorBandTicks

/-! Finite path schedules. A path can have zero mass on any draw. The
partition is fixed before the draw, so averaging a band schedule amounts
to summing the averages of the paths in that band. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold.Bands

variable {ι : Type} {k : Fin 3} {q : ℕ}

structure PathsAt (ι : Type) (k : Fin 3) (q : ℕ) where
  paths : Finset ι
  key : ι → PathKey
  mass : ι → Bucket q → Ticket → ℚ
  pos : ∀ i ∈ paths, ∀ a r, 0 ≤ mass i a r
  valid : ∀ i ∈ paths, ∀ a r, mass i a r ≠ 0 → (key i).Valid k q

def PathsAt.sched (p : PathsAt ι k q) (plan : Plan) (c : Case)
    (a : Bucket q) (r : Ticket) : ℚ :=
  schedule plan k q p.paths p.key (fun i => p.mass i a r) c

def PathsAt.members (p : PathsAt ι k q) (plan : Plan) (c : Case) : Finset ι :=
  p.paths.filter fun i => (p.key i).Matches plan k q c

theorem PathsAt.nonneg (p : PathsAt ι k q) (plan : Plan) (c : Case) (a : Bucket q)
    (r : Ticket) : 0 ≤ p.sched plan c a r :=
  schedule_nonneg plan k q p.key (mass := fun i => p.mass i a r)
    (fun i hi => p.pos i hi a r) c

theorem PathsAt.dom (p : PathsAt ι k q) (plan : Plan) (hq : 0 < q)
    (a : Bucket q) (r : Ticket) (cover : 1 ≤ ∑ i ∈ p.paths, p.mass i a r) :
    1 ≤ ∑ c ∈ cases plan k q, p.sched plan c a r := by
  unfold sched
  rw [schedule_sum plan hq _ (fun i hi => p.valid i hi a r)]
  exact cover

theorem PathsAt.average (p : PathsAt ι k q) (plan : Plan) (c : Case) :
    avg (fun a => avg (p.sched plan c a)) =
      ∑ i ∈ p.members plan c, avg (fun a => avg (p.mass i a)) := by
  have eq : ∀ a r, p.sched plan c a r = ∑ i ∈ p.members plan c, p.mass i a r := by
    intro a r
    rw [members, sum_filter]
    rfl
  simp_rw [show ∀ a, p.sched plan c a = fun r => ∑ i ∈ p.members plan c, p.mass i a r
    from fun a => funext (eq a)]
  rw [← avg_fsum]
  exact congrArg avg (funext fun a => avg_fsum (p.members plan c) _)

theorem PathsAt.compare (p : PathsAt ι k q) (plan : Plan) (c : Case)
    (price : ι → ℚ) {bound : ℚ}
    (localPrice : ∀ i ∈ p.members plan c, avg (fun a => avg (p.mass i a)) ≤ price i)
    (bill : ∑ i ∈ p.members plan c, price i ≤ bound) :
    avg (fun a => avg (p.sched plan c a)) ≤ bound := by
  rw [p.average]
  exact (sum_le_sum localPrice).trans bill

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
#print axioms PathsAt.dom
#print axioms PathsAt.compare
end InteriorFold.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry
