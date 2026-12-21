import Uniform2754CarrierPathCost
import Uniform2754CarrierLaneDerivative

/-! Realize the day-32 raw menu charge by one-pool physical lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section

def rawBlock (r : Ranked) (k i : ℕ) (ws : List ℕ) : Block :=
  ⟨k,r.a-k,i,(indices ws).1,(indices ws).2.1,(indices ws).2.2,
    r.weights i,(ws.map fee).prod⟩

def rawLane (r : Ranked) (H k v y : ℕ) (ws : List ℕ) :=
  if (indices ws).1 = v+r.menu.input.e ∧ (indices ws).2.1 = r.menu.input.e then
    ∑ i ∈ range (r.a+1), ∑ b ∈ range (H+1),
      unscale H (r.seeds i) b * lane true (rawBlock r k i ws)
        ⟨i,0,b,0,0⟩ ⟨k,r.a-k+r.menu.input.e,v+y,0,0⟩
  else 0

theorem raw_eq (r : Ranked) (H k v y : ℕ) (hk : k ≤ r.a) (ws : List ℕ) :
    rawLane r H k v y ws =
      Ranked.selectPath (v+r.menu.input.e) r.menu.input.e (r.lanes H y) ws := by
  unfold rawLane Ranked.selectPath
  by_cases h : (indices ws).1 = v+r.menu.input.e ∧ (indices ws).2.1 = r.menu.input.e
  · have hit := h
    rw [if_pos hit,if_pos hit,Ranked.lanes,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := physical true (rawBlock r k i ws) 0 y H (unscale H (r.seeds i))
      (encode_seed H (r.seeds i)).support
    simp only [source,target,rawBlock,hit.1,hit.2,Nat.add_sub_cancel,Nat.add_zero,
      if_true,Block.departures,Block.opened,Nat.add_sub_of_le hk,rate] at h ⊢
    rw [h]
    ring
  · simp [h]

theorem fee_lane (r : Ranked) (H k v y : ℕ) (hk : k ≤ r.a)
    (len : r.menu.input.fs.length ≤ 4) :
    r.fee H v y = ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (rawLane r H k v y)).sum := by
  rw [Ranked.fee_paths r H v y len]
  simp only [funext (raw_eq r H k v y hk)]

theorem cost_lane (rs : List Ranked) (H k v y : ℕ)
    (ok : ∀ r ∈ rs, k ≤ r.a ∧ r.menu.input.fs.length ≤ 4) :
    Ranked.cost H v y rs =
      (rs.map fun r => ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (rawLane r H k v y)).sum).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hk,len⟩ := ok r (by simp)
    rw [Ranked.cost,fee_lane r H k v y hk len,ih (fun s hs => ok s (by simp [hs])),
      List.map_cons,List.sum_cons]

#print axioms cost_lane
#print axioms fee_lane
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
