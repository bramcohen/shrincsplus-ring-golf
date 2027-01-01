import HeavyCenterOffer2752
import Uniform2754LatePrefixBound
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

theorem center_gate (k : Fin 3) (z : Key) (tr : Trace n j) (x : Ticket) (y : Bucket n) :
    centerTariff k z tr x y =
      if (decode k x y tr).C.card = z.1 then tariff k z.2 tr x y else 0 := by
  simp only [centerTariff,centerOffer,TraceQuote.price,tariff,ite_mul,zero_mul]
  <;> rfl

theorem center_nonneg (k : Fin 3) (z : Key) (tr : Trace n j) (x : Ticket) (y : Bucket n) :
    0 ≤ centerTariff k z tr x y := by
  rw [center_gate]
  split
  · exact tariff_nn _ _ _ _ _
  · exact le_rfl

theorem center_positive {z : Key} {tr : Trace n j} {y : Bucket n}
    (pos : 0 < centerTariff k z tr x y) :
    (decode k x y tr).C.card = z.1 ∧ centerTariff k z tr x y = tariff k z.2 tr x y ∧
      0 < tariff k z.2 tr x y := by
  rw [center_gate] at pos ⊢
  split at pos
  · next h => exact ⟨h,if_pos h,pos⟩
  · exact (lt_irrefl _ pos).elim

def centerEnd (r : Row) (z : Key) (s : State) :=
  if min r.lanes s.center = z.1 then terminal r z.2.recent z.2.high z.2.mid s else 0

theorem centerEnd_nn (r : Row) (z : Key) (s : State) : 0 ≤ centerEnd r z s := by
  unfold centerEnd terminal
  split_ifs <;> norm_num

theorem center_done (lo : 12 ≤ j) (z : Key) {u : Frame n j}
    (ok : validFrame k (centerTariff k z) (j+1) u) (a : Ticket) (b : Bucket n)
    (ha : u.P a) (hb : history u.H b) :
    centerTariff k z u.prefixTrace a b ≤ u.factor * centerEnd (rowFor k n j) z u.state := by
  by_cases pos : 0 < centerTariff k z u.prefixTrace a b
  · obtain ⟨_,μ,p,D,h⟩ := ok
    have facts := h.localFacts ⟨a,b,u.prefixTrace⟩ ⟨pos,ha,hb,fun _ _ => rfl⟩
    obtain ⟨c,eq,full⟩ := center_positive pos
    have sz : (decode k a b u.prefixTrace).C.card ≤ n := by
      simpa using card_le_univ (decode k a b u.prefixTrace).C
    have same : u.state.center = (decode k a b u.prefixTrace).C.card := by
      rw [decoded_C]
      exact facts.core.center
    have clip : min (rowFor k n j).lanes u.state.center = z.1 := by
      rw [same,min_eq_right sz,c]
    rw [eq,facts.paid,centerEnd,if_pos clip]
    exact terminal_price lo z.2 facts.core facts.flags facts.disc full
  · exact (le_of_not_gt pos).trans (mul_nonneg ok.1 (centerEnd_nn _ _ _))

#print axioms center_gate
#print axioms center_nonneg
#print axioms center_positive
#print axioms centerEnd_nn
#print axioms center_done
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
