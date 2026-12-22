import Uniform2754LightAutoTag
import Uniform2754LightEndFit

/-! UNTESTED. The first five rows feed the two tail tables. The root
reads only the slots. No externally supplied cap fields remain. -/
namespace Uniform2754.LightLiveFit
open Uniform2754.LightPriceDigits Uniform2754.LightCountBill

variable (u q : Nat)
  (last : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
  (base : Nat → Nat → Nat → Nat) (T : Nat → Nat → Nat → Counts)
  (K : Nat → Nat → Bool → Lanes)

def tailInput :=
  autoStock base (autoTag u q (base 0) last base T K 4) 2

def fittedStock (b : Nat) :=
  if b = 1 then fitRootInput u q base (tailInput u q last base T K) T K
  else autoStock base (autoTag u q (base 0) last base T K (6-b)) b

theorem full_auto (k x : Nat) (lim : k+x ≤ q) :
    liveFullFixed u q k x (base 0) last (autoTag u q (base 0) last base T K 0)
      base (fittedStock u q last base T K) (fun b => T b k x) (fun b => K b k)
      (autoTag u q (base 0) last base T K)
      (fitSlots u q base (tailInput u q last base T K) T K)
      (fitExtra u q base (tailInput u q last base T K) T K)
      (fitHits u q base (tailInput u q last base T K) T K) = true := by
  have head := liveHead_auto u q k x lim (base 0) last base (fittedStock u q last base T K)
    T K (fun m lt => by
      rw [fittedStock, if_neg (by omega), show 6-(7-(m+1)) = m by omega])
  unfold liveFullFixed liveFull
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨head,
    fitEnds_pass u q base (tailInput u q last base T K) T K k x lim⟩

#print axioms full_auto
end Uniform2754.LightLiveFit
