import HeavyCenterBackward2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

theorem center_frame (hj : j < 44) (lo : 12 ≤ j) (z : Key) {t : ℕ} (ht : t ≤ j+1)
    (u : Frame n j) (ok : Coherent k (centerTariff k z) t u) :
    (Frame.node (centerTariff k z) t u).charge ≤
      Frame.allowance u (centerFuture (rowFor k n j) z t) := by
  induction ht using Nat.decreasingInduction generalizing u with
  | self =>
    rw [show centerFuture (rowFor k n j) z (j+1) = centerEnd (rowFor k n j) z by
      unfold centerFuture rowFor
      dsimp only
      rw [Nat.sub_self,centerBack]]
    exact Frame.finish _ u _ (center_done lo z ok.1)
  | of_succ t le ih =>
    have ht : t ≤ j := by omega
    have sound : SoundTrace k (centerTariff (n:=n) (j:=j) k z) :=
      fun _ pos => (tariff_pos (center_positive pos).2.2).1
    obtain ⟨l,good,hit,cost⟩ := frame_step sound hj ht ok
    have covered := Frame.cover _ t u l (center_nonneg k z) hit
    rw [List.map_map] at covered
    rw [centerFuture_step (rowFor k n j) z ht]
    refine covered.trans (le_trans ?_ (cost _ (centerBack_nn _ _ _)))
    apply List.sum_le_sum
    intro v hv
    exact ih v (good v hv)

theorem center_full (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (z : Key) :
    2^256 * mass k hn hj z ≤ centerFull (rowFor k n j) z := by
  rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℚ) < 2^256)]
  refine (center_trace k hn hj z).trans ?_
  refine le_trans (box_root k (fun x y => ∑ tr : Trace n j, centerTariff k z tr x y)
    j (centerFuture (rowFor k n j) z 0) ?_) (center_root _ _ (Event.limits k).1)
  intro o S
  have bound := center_frame hj lo z (Nat.zero_le _) (Frame.first k o S)
    (initial_coherent k (centerTariff k z) o S)
  rw [Frame.first_node] at bound
  simpa only [Node.charge,rootNode,Frame.allowance,Frame.first,one_mul] using bound

#print axioms center_frame
#print axioms center_full
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
