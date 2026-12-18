import Alias29ContactsPairReach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 980000
set_option maxRecDepth 9000
variable {b u : ℕ} {s : Status}

def tariff (u b i age tag : ℕ) : ℚ :=
  if age = 0 then 1 else if age = 4 then startRate u b else enter age i tag / (4096:ℚ)

theorem oldEnough (w : Width u) (t : b<11) (d : 3≤b) : (1:ℚ)/4096 ≤ startRate u b := by
  obtain ⟨p,h,_⟩ := of_decide_eq_true (startCertified w ⟨b,t⟩)
  have y : (0:ℚ)<↑(den u b) := by exact_mod_cast p
  rw [startRate,div_le_div_iff₀ (by norm_num) y,one_mul]
  exact_mod_cast h d

theorem tariffRate (w : Width u) (t : b<11) (h : Legal b s) (i : ℕ) :
    s.rate u b i ≤ tariff u b i (ageAt b s) (badge s) := by
  cases s with
  | centered => simp [Status.rate,ageAt,tariff]
  | pending => simp [Status.rate,ageAt,tariff]
  | released a j r d =>
    have l := h.1
    by_cases q : 4≤b-a
    · rw [Status.rate,ageAt,min_eq_left q,tariff,if_neg (by decide),if_pos rfl,
        enter,if_neg (by omega),if_neg (by omega),if_neg (by omega),Nat.cast_one]
      exact oldEnough w t (by omega)
    rw [Status.rate,ageAt,min_eq_right (by omega),tariff,if_neg (by omega),if_neg (by omega),badge]

theorem terminalPair (h : Legal 11 s) :
    s.pairRate = (if ageAt 11 s=0 then 0 else enter (ageAt 11 s) 0 (badge s) / (2048:ℚ)) := by
  cases s with
  | centered => rfl
  | pending => norm_num [Status.pairRate,ageAt,enter]
  | released a i r d =>
    have l := h.1
    rw [Status.pairRate,ageAt,if_neg (by omega),badge]
    by_cases q : 4≤11-a
    · rw [min_eq_left q,enter,if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    rw [min_eq_right (by omega)]

theorem terminalGuard (h : Legal 11 s) :
    s.guardRate = guard (ageAt 11 s) (badge s) / (2048:ℚ) := by
  cases s with
  | centered => norm_num [Status.guardRate,guard,ageAt]
  | pending => norm_num [Status.guardRate,guard,ageAt]
  | released a i r d =>
    rw [Status.guardRate,ageAt,badge]
    by_cases q : 4≤11-a
    · rw [min_eq_left q,guard,if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    rw [min_eq_right (by omega)]

#print axioms tariffRate
#print axioms terminalPair
#print axioms terminalGuard
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
