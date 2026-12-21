import Uniform2754ChainLateProofDpTurns
import Uniform2754ChainLateProofDpBox
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open CensusDp
variable {n j t : ℕ} {k : Fin 3}

theorem turn_cover {B : Type} (U : Finset (Sample n j))
    (inj : Set.InjOn (tickets (n:=n) (j:=j)) (↑U))
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop) (x : Ticket) (y : Bucket n)
    (ht : t < 46) (C : Finset (Fin n)) (eq : X = pathPrefix k x t)
    (lanes : ∀ i ∈ C, Y i = pathPrefix k (y i) t)
    (sub : ∀ d ∈ U, X d.1 ∧ ∀ i, Y i (d.2.1 i))
    (S : Finset B) (turn : B → Bool) (bits : B → Fin n → Bool)
    (cost : B → ℚ) (nn : ∀ s ∈ S, 0 ≤ cost s) (fee : Sample n j → ℚ)
    (hit : ∀ d ∈ U, ∃ s ∈ S, Event.turn d.1 t = turn s ∧
      (∀ i ∈ C, Event.turn (d.2.1 i) t = bits s i) ∧ fee d ≤ cost s) :
    (∑ d ∈ U, fee d * atomMass d) ≤
      boxMass X Y * ((∑ s ∈ S, cost s) * (1/2)^(C.card+1)) := by
  let F := fun s => U.filter fun d => Event.turn d.1 t = turn s ∧
    ∀ i ∈ C, Event.turn (d.2.1 i) t = bits s i
  refine (sum_cover U S F (fun d => fee d * atomMass d)
    (fun s d => cost s * atomMass d) (fun s hs d _ => mul_nonneg (nn s hs) (atom_nn d))
    ?_).trans ?_
  · intro d hd
    obtain ⟨s,hs,hx,hy,le⟩ := hit d hd
    exact ⟨s,hs,mem_filter.mpr ⟨hd,hx,hy⟩,mul_le_mul_of_nonneg_right le (atom_nn d)⟩
  · rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro s hs
    have bound := terminal_box (F s) (inj.mono (show (↑(F s) : Set (Sample n j)) ⊆ ↑U from
      fun _ m => (mem_filter.mp m).1)) (fixedTurn X t (turn s)) (fixLanes Y t C (bits s)) (by
        intro d hd
        obtain ⟨m,hx,hy⟩ := mem_filter.mp hd
        have h := sub d m
        refine ⟨⟨h.1,hx⟩,fun i => ?_⟩
        unfold fixLanes
        split
        · exact ⟨h.2 i,hy i ‹_›⟩
        · exact h.2 i)
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left bound (nn s hs)).trans (le_of_eq ?_)
    unfold boxMass
    rw [prefix_half _ _ ht eq,lanes_half _ _ ht _ lanes,pow_succ (1/2:ℚ) C.card]
    ring

#print axioms turn_cover
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
