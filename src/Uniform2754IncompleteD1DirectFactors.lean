import Uniform2754IncompleteD1LaneRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily
open _root_.Uniform2754.D1.Fresh

variable {r : Row} {s : State} {c t : ℕ} {F : ℕ → State → ℚ}

def represents (r : Row) (c : ℕ) (F : ℕ → State → ℚ) :=
  ∀ s, Factors r.width c s.count (fun q => F q s)

theorem actionFactor (h : represents r c F) (price : Price) (t : ℕ) (s : State)
    (m : Marks) (v : Move) :
    Factors r.width c (s.count + v.added)
      (fun q => actionValue price (atLoad r q) t (F q) s m v) := by
  have nn : 0 ≤ multiplier price r t s m v := by
    unfold multiplier
    dsimp only
    split <;> positivity
  exact (h (target r t s m v)).scale nn

theorem directFactor (h : represents r c F) (flat : uniformAt r t s)
    (price : Price) (m : Marks) (next : ℕ) (a : Bool) :
    Factors r.width c s.count
      (fun q => directPart price (atLoad r q) t (F q) s m next a) := by
  let v := fun q test => actionValue price (atLoad r q) t (F q) s m (directMove s next a test)
  let z : ℚ := if a then 1 else (s.count-s.busy : ℕ)
  let p := fun dist => (point r.width t dist (a && decide (t < r.start)) : ℚ) / unit
  let pay := fun q d => _root_.Uniform2754.D1.Fresh.draw s.count a.toNat q * v q d
  have part (d : Check) : Factors r.width c s.count (fun q => pay q d) :=
    (actionFactor h price t s m (directMove s next a d)).advance
  have nn (dist : ℕ) : 0 ≤ p dist := by unfold p; positivity
  have nz : 0 ≤ z := by unfold z; split <;> positivity
  have ha := (part .skip).scale (show 0 ≤ z * (p 2049 + p 1024) / 2 from
    div_nonneg (mul_nonneg nz (add_nonneg (nn _) (nn _))) (by norm_num))
  have hb := (part .leave).scale (show 0 ≤ z * p 1024 / 2^(rebate r t s && !s.pending).toNat from
    div_nonneg (mul_nonneg nz (nn _)) (by positivity))
  have hc := (part .join).scale (show 0 ≤ z * p 2049 / 2 from
    div_nonneg (mul_nonneg nz (nn _)) (by norm_num))
  by_cases age : oldEnough r t a 9 = true
  · apply ((ha.add hb).add hc).congr
    intro q _
    have le : a = true → s.slots (atLoad r q) a ≤ q := by
      rintro rfl
      exact Nat.sub_le q _
    rw [directPart,if_pos (show oldEnough (atLoad r q) t a 9 = true from age),directCost,
      totalFlat flat q _ _ _ a le,totalFlat flat q _ _ _ a le,Nat.cast_mul,Nat.cast_mul,
      slotRatio]
    change _ = (_ + _) / 2 * _ + _ / 2^(rebate r t s && !s.pending).toNat * _ + _
    unfold pay v z p
    ring
  apply Factors.zero.congr
  intro q _
  rw [directPart,if_neg (show ¬oldEnough (atLoad r q) t a 9 = true from age)]

#print axioms directFactor
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
