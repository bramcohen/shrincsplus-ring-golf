import Uniform2754LightNarrowPairs
import Uniform2754LightBroadSix

/-! UNTESTED. Split the table by total arrival count so each check uses
one radix and the same number of output sides throughout. -/
namespace Uniform2754.LightMatrixBank

def stripe (M : Bank) (u b n : Nat) :=
  if n ≤ 5 then
    (List.range (n+1)).all fun e =>
      sixNarrow M u b e (n-e) false && sixNarrow M u b e (n-e) true
  else
    (List.range (n+1)).all fun e => broadSix M u b e (n-e)

theorem stripe_sound {M : Bank} {u b n : Nat} (ok : stripe M u b n = true)
    (e : Nat) (he : e ≤ n) : splitCheck M u b e (n-e) = true := by
  have mem : e ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  unfold stripe at ok
  split at ok
  · have small : e+(n-e) ≤ 5 := by omega
    have both := List.all_eq_true.mp ok e mem
    rw [Bool.and_eq_true] at both
    rw [splitCheck, if_pos small, Bool.and_eq_true]
    exact ⟨six_of_narrow M u b e (n-e) false small both.1,
      six_of_narrow M u b e (n-e) true small both.2⟩
  · rw [← broadSix_eq M u b e (n-e) (by omega)]
    exact List.all_eq_true.mp ok e mem

#print axioms stripe_sound
end Uniform2754.LightMatrixBank
