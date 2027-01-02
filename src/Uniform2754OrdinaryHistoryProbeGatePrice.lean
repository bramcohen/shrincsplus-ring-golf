import Uniform2754OrdinaryHistoryProbeSeparable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


namespace Separable
section
variable {F : Ticket → ℚ} (L : Separable F) (k : Fin 3) (j : ℕ) (r : Ticket)
    (q : Probe) (T : Finset Probe)
def forced (F : Ticket → ℚ) (n : ℕ) (x : Bucket n) :=
  fun a => F a * Masks.ind (probe k j r a q) *
    ∏ p ∈ T,Masks.ind (probe k j r a p ∨ collect k j r x p)

def witness (n : ℕ) (x : Bucket n) : Separable (forced k j r q T F n x) :=
  (L.times (literal k j r q Masks.ind)).times
    (many T (fun p a => Masks.ind (probe k j r a p ∨ collect k j r x p))
      (fun p => literal k j r p (fun e => Masks.ind (e ∨ collect k j r x p))))

theorem needRemainder {n : ℕ} (x : Bucket n) (a : Ticket) :
    (∏ p ∈ T,Masks.ind (probe k j r a p ∨ collect k j r x p)) =
    Masks.ind (funded k j r (T.filter fun p => ¬probe k j r a p) x) := by
  have e : funded k j r (T.filter fun p => ¬probe k j r a p) x ↔
      ∀ p ∈ T,probe k j r a p ∨ collect k j r x p := by
    constructor
    · exact fun h p hp => or_iff_not_imp_left.mpr (fun m => h p (mem_filter.mpr ⟨hp,m⟩))
    intro h p hp
    exact (h p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2
  rw [e]
  by_cases h : ∀ p ∈ T,probe k j r a p ∨ collect k j r x p
  · rw [Masks.ind,if_pos h]
    exact prod_eq_one fun p hp => if_pos (h p hp)
  rw [Masks.ind,if_neg h]
  push Not at h
  obtain ⟨p,hp,u,v⟩ := h
  exact prod_eq_zero hp (if_neg (not_or.mpr ⟨u,v⟩))
end

variable {F : Ticket → ℚ} (L : Separable F) (k : Fin 3) (j : ℕ) (r : Ticket)
    (q : Probe) (T : Finset Probe)

def charged (n : ℕ) (v : ℕ → ℚ) :=
  avg (fun x : Bucket n => ((∏ i,F (x i)) * v (countHits k j r q x)) *
    avg (L.witness k j r q T n x).price)

theorem swapped (n : ℕ) (v : ℕ → ℚ) :
    (avg fun a : Ticket => if probe k j r a q then
      F a * adjusted k j r F (T.filter fun p => ¬probe k j r a p) q n v else 0) =
    L.charged k j r q T n v := by
  unfold charged
  simp_rw [←Separable.mean,←avgTimes]
  rw [Paired.swapAvg]
  apply congrArg avg
  funext a
  simp only [adjusted]
  unfold forced
  by_cases h : probe k j r a q
  · rw [if_pos h,←avgTimes]
    apply congrArg avg
    funext x
    rw [needRemainder,Masks.ind,if_pos h,probeInvoice]
    ring
  simp [Masks.ind,h,avgConst]

theorem chargePivot (n : ℕ) (hq : q ∈ T) :
    weightedSweep k j r F (n+1) T =
      (n+1:ℚ)*L.charged k j r q T n reciprocalHits := by
  rw [pivotExact k j r F T q n hq,L.swapped]
end Separable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
