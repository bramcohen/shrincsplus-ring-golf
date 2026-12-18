import Alias29PinEndRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Paired
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
def oldEnough (t : ℕ) : Status → Prop
  | .pending => True
  | .centered => False
  | .released a i _ _ => 4*a+i+1+8 ≤ t
def endUnits : Status → ℕ
  | .pending => 1
  | .centered => 0
  | .released a i _ _ => if 4*a+i+1+11 ≤ 36 then 1 else 8
theorem endPending {u t : ℕ} (hu : Width u) (l : 36 ≤ t) (r : t ≤ 44) :
    startPin u 9 t .pending ≤ 1/2048 := by
  have k : ∀ j : Fin 9, (ceiling (u*2^(36+j.val))-2^(36+j.val)/2049)*2048 ≤
      2^(36+j.val)*(u-1) := by
    rcases hu with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨j,h⟩ : ∃ j : Fin 9, t=36+j.val := ⟨⟨t-36,by omega⟩,by simp;omega⟩
  subst t
  have v : 0<u-1 := by rcases hu with rfl|rfl|rfl <;> decide
  rw [startPin,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast k j
theorem unitsBound {u t : ℕ} {g : Status}
    (hu : Width u) (l : 36 ≤ t) (r : t ≤ 44) (ok : oldEnough t g)
    (v : ∀ a i rad m, g=.released a i rad m → 1 ≤ prepaid rad m) :
    startPin u 9 t g ≤ (endUnits g:ℚ)/2048 := by
  cases g with
  | pending => simpa only [endUnits,Nat.cast_one] using endPending hu l r
  | centered => exact False.elim ok
  | released a i rad m =>
    have h := v a i rad m rfl
    have e : (1:ℚ) ≤ prepaid rad m := by exact_mod_cast h
    change 4*a+i+1+8 ≤ t at ok
    rw [startPin]
    refine (div_le_self (by unfold siteRate;positivity) e).trans ?_
    rw [siteRate,div_le_div_iff₀ (by positivity) (by positivity)]
    have k : ceiling (2^(t-(4*a+i+1))) * 2048 ≤ endUnits (.released a i rad m) * 2^(t-(4*a+i+1)) := by
      rw [endUnits]
      split_ifs <;> apply byAge <;> omega
    exact_mod_cast k
#print axioms unitsBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
