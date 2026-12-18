import Uniform2754ChainRepairGrossLast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths

def ticketPrice (x : Option (Fin 11)) (f : StatePrice) (k d : ℕ) : ℚ :=
  match x with
  | none => many byVisits f k d 0 univ
  | some j => uniformPrice j (fun _ _ => f) 0 k d

def observed (x : Option (Fin 11)) (A : Finset (Fin n)) (v : DrawRanks n) (r : Fin n → Run) : Set4 :=
  match x with
  | none => openMask A r
  | some j => (holes (4*j.val) v A r).toFinset

theorem ticketEq (x : Option (Fin 11)) (f : StatePrice) (h : K⊆A) :
    ticketPrice x f K.card (A.card-K.card) =
      avg (fun v => ∑ r∈incomingRuns A K,
        shares A r * f (final r).card (observed x A v r)) := by
  cases x with
  | none =>
    change many byVisits f K.card (A.card-K.card) 0 univ =
      avg (fun _ : DrawRanks n => directSum A K f)
    rw [avgConst,counted h,_root_.Uniform2754.Transition.allCounts]
  | some j => exact (quantitative j (fun _ _ => f) 0 h).symm

def dot (a : ℕ) (W f : StatePrice) :=
  ∑ i∈range (a+1),∑ M : Set4,W i M * f i M

def atom (i : ℕ) (M : Set4) : StatePrice := fun j T => if i=j ∧ M=T then 1 else 0
def grid (x : Option (Fin 11)) (k d : ℕ) : StatePrice :=
  fun i M => ticketPrice x (atom i M) k d

theorem ticketDot (x : Option (Fin 11)) (f : StatePrice) (k d : ℕ) :
    ticketPrice x f k d = dot (k+d) (grid x k d) f := by
  let A : Finset (Fin (k+d)) := univ
  have ca : A.card=k+d := by simp [A]
  obtain ⟨K,h,e⟩ := exists_subset_card_eq (show k≤A.card by omega)
  have u (g : StatePrice) := ticketEq x g h
  simp only [ca,e,show k+d-k=d by omega] at u
  let line (v : DrawRanks (k+d)) (g : StatePrice) :=
    ∑ r∈incomingRuns A K,shares A r * g (final r).card (observed x A v r)
  unfold dot grid
  simp_rw [u]
  have right {V : Type} [Fintype V] (g : V → ℚ) (b : ℚ) :
      avg g * b=avg (fun v => g v*b) := by rw [avg,avg,←sum_mul];ring
  simp_rw [right]
  rw [←avgTerms _ _ (fun i M v => line v (atom i M)*f i M)]
  apply congrArg avg
  funext v
  unfold line
  simp only [sum_mul]
  conv_rhs => enter [2,i];rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r m => ?_
  have l := card_le_card (bothTraced (mem_filter.mp m).1).2
  rw [ca] at l
  rw [sum_eq_single_of_mem (final r).card (mem_range.mpr (by omega))]
  · simp [atom,mul_ite,ite_mul]
  intro i _ ne
  simp [atom,ne]
#print axioms ticketDot

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

