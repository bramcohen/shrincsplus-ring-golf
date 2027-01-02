import Uniform2752InteriorBandSieveUpperRef
import Uniform2752LargeFirstPlan

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveUpperRef (B T Tail falling smallLoop small)
open Reentry.LargePort.FirstCover

def tailAt (r m g : ℕ) (c : ℤ) (k : ℕ) : Tail :=
  (k, max 1 (4*g*T), Uniform2752InteriorBandSieveUpperRef.falling r (m+k) * (3*(4*g))^k,
    B^(m+k) * ∏ i ∈ range k, (c.toNat - 8*i))

theorem loop_tail (q r m g : ℕ) (c : ℤ) (left f k : ℕ)
    (eq : m+k+left = q) (fuel : left ≤ f) :
    smallLoop q r m g c (max 1 (4*g*T)) f k (tailAt r m g c k).2.2.1
      (tailAt r m g c k).2.2.2 =
      tailAt r m g c (extendList r m (4*g) c.toNat left k) := by
  induction left generalizing f k with
  | zero =>
    cases f with
    | zero => rfl
    | succ f =>
      rw [smallLoop,if_neg (by omega : ¬ ((8*k : ℤ) < c ∧ m+k < q))]
      rfl
  | succ n ih =>
    cases f with
    | zero => omega
    | succ f =>
      have age : (8*k : ℤ) < c ∧ m+k < q ↔ 8*k < c.toNat := by omega
      have cost : (c - 8*k).toNat = c.toNat - 8*k := by omega
      rw [smallLoop,extendList]
      simp only [age,cost,T,B]
      by_cases live : 8*k < c.toNat
      case neg =>
        rw [if_neg live,if_neg (by exact fun h => live h.1)]
        rfl
      simp only [if_pos live, and_iff_right live]
      split
      next stop =>
        rw [if_neg (not_lt_of_ge stop)]
        rfl
      next go =>
        rw [if_pos (lt_of_not_ge go)]
        refine Eq.trans ?_ (ih f (k+1) (by omega) (by omega))
        have num : (tailAt r m g c k).2.2.1 * ((r-m-k)*3*(4*g)) =
            (tailAt r m g c (k+1)).2.2.1 := by
          have succ : Uniform2752InteriorBandSieveUpperRef.falling r (m+k+1) = Uniform2752InteriorBandSieveUpperRef.falling r (m+k) * (r-(m+k)) := rfl
          simp only [tailAt,← Nat.add_assoc,succ,pow_succ,Nat.sub_sub]
          ring
        have den : (tailAt r m g c k).2.2.2 * (B*(c.toNat-8*k)) =
            (tailAt r m g c (k+1)).2.2.2 := by
          simp only [tailAt,← Nat.add_assoc,pow_succ,prod_range_succ]
          ring
        simp only [B] at den
        rw [num,den]
        rfl

theorem small_eq {q r m g : ℕ} {c : ℤ} (size : m ≤ q) (fit : c.toNat ≤ 8*(q-m)) :
    small q r m c g = some (tailAt r m g c (takeCount q r m (4*g) c.toNat)) := by
  rw [small,if_neg (by omega : ¬ (q < m ∨ (8*(q-m) : ℤ) < c)),
    takeCount,if_neg (not_lt_of_ge fit)]
  simpa [tailAt] using congrArg some (loop_tail q r m g c (q-m) q 0 (by omega) (by omega))

#print axioms small_eq
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
