import Uniform2754ChainLateProofPeriods
import Uniform2754ChainLateProofSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def peakSet (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (s : Finset (Fin n)) :=
  (∀ i ∈ s, 1 < rawFactor k x (y i) j (r i)) ∧
  Set.InjOn (fun i => (r i-1)/4) (↑s) ∧
  ∀ i, 1 < rawFactor k x (y i) j (r i) → ∃ a ∈ s, (r a-1)/4 = (r i-1)/4 ∧
    rawFactor k x (y i) j (r i) ≤ rawFactor k x (y a) j (r a)

theorem isPeak {v : Population k n j x} {b y : Bucket n} (g : generated v b)
    (hit : history v.H y) : peakSet k x y j v.r (exactSnapshot v).keep := by
  unfold peakSet
  simp_rw [← actualFactor g hit]
  obtain ⟨sub,inj,high⟩ := (premiumSelection v).choose_spec
  refine ⟨?_,inj,?_⟩
  · intro i hi
    obtain ⟨mem,d⟩ := mem_filter.mp (sub hi)
    rw [feeAt,if_pos mem,priorFee,if_neg d]
    split <;> norm_num
  · intro i hi
    apply high
    by_cases m : i ∈ v.R
    · refine mem_filter.mpr ⟨m,?_⟩
      intro d
      simp [feeAt,m,priorFee,d] at hi
    · simp [feeAt,m] at hi

def menu (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) :=
  (Fintype.piFinset (fun i => starts k x (y i) j)).filter fun key =>
    ∃ r s, admitsKey k x y j key r ∧ peakSet k x y j r s ∧ runProfile j r s = p

variable (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket)
theorem included (p : Profile) (y : Bucket n) (a : Schedule n j)
    (h : a ∈ routeSet k hn hj x p y) : runKey k x y a ∈ menu k x y j p := by
  obtain ⟨H,m,rfl⟩ := mem_image.mp h
  obtain ⟨m',hy⟩ := mem_filter.mp m
  obtain ⟨mem,label⟩ := mem_filter.mp m'
  obtain ⟨b,_,g⟩ := builtFrom k hn hj x mem
  have hit : history (representative k hn hj x H).H y := by
    rw [(represents k hn hj x mem).1]
    exact hy
  have z := assignedPlan k hn hj x mem hy
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (keyMem z.1),
    _,_,⟨_,z,rfl⟩,isPeak g hit,(labelByPeriod g).symm.trans label⟩

#print axioms included
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
