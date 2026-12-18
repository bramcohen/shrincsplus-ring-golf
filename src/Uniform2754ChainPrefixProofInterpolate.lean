import Uniform2754ChainPrefixProofPower
import Uniform2754ChainPrefixProofMajor
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}

structure Expansion (n : ℕ) (Y : Pay) where
  base : Fin (n+1) → ℚ
  factor : Mask → Fin (n+1) → ℕ → ℚ
  exactAt : ∀ m a s, a ≤ n → s ≤ n →
    Y m a s = ∑ t, factor m t a * base t ^ s

variable {Y : Pay}

def interpolate (E : Expansion n Y) (b : Fin 11) (c u k : ℕ) (f : Bits 4)
    (e : Bool) (p : Bool → ℕ) :=
  ∑ d : Mask, Masks.ind (fits c d) * ∑ t,
    atPoint b c u k f d (needMask e d) (E.factor (needMask e d) t) (E.base t) p n

theorem expandMask (E : Expansion n Y) (h : Tracks b.val g w)
    (c u : ℕ) (f : Bits 4) (d m : Mask) :
    (∑ l : Labeling m (Fin n), ∑ x : Choices g u b.val f (role l),
      maskFee b c u g (picked x) * digitCost b c d (picked x) *
        Y m (engaged (picked x)).card (stays (picked x))) =
    ∑ p : Pick (Fin n), weight g u b.val p *
      ∑ t, atPoint b c u w.k f d m (E.factor m t) (E.base t) (load p) n := by
  have eq (r : Fin n → Choice) : Y m (engaged r).card (stays r) =
      ∑ t, E.factor m t (activeChoices r).card * E.base t ^ stays r := by
    exact E.exactAt m _ _ ((card_le_univ _).trans (by simp))
      ((card_le_univ _).trans (by simp))
  simp_rw [eq,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (p : Pick (Fin n)) (t : Fin (n+1)) =>
    weight g u b.val p * atPoint b c u w.k f d m (E.factor m t) (E.base t) (load p) n)]
  conv_lhs =>
    arg 2;ext l;rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [←h.k]
  exact powerMatrix b c u f d m (E.factor m t) (E.base t) h.reach.1

theorem readout (E : Expansion n Y) (h : Tracks b.val g w)
    (c u : ℕ) (f : Bits 4) (e : Bool) :
    direct b c u f e g Y =
      ∑ p : Pick (Fin n), weight g u b.val p * interpolate E b c u w.k f e (load p) := by
  unfold direct interpolate
  simp_rw [expandMask E h c u f]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun d _ => ?_
  ring

#print axioms readout
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
