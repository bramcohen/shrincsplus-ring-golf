import Uniform2754ChainThreeReleaseTrace
import Uniform2754ChainThreeReturnFactor
import Uniform2754ChainRepairPhysicalJoinRate

/-!
UnitReturn §3, before pooling C and D. Each direct D exit contributes 3/4.
A centered departure to B or C contributes 1/2. Counting only these guaranteed
unit releases is sufficient. The bounds use the original operation counts.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option Elab.async false
namespace Coins.Account.ReturnCharge
open PhysicalRanks Paired Wide.Repair.Hybrid Rolling Paths
variable {n s : ℕ}

def far (u : Operation) (p : Lane) :=
  takeBit (u ≠ .idle ∧ u.tags = false ∧ p = .d)

def unitBC (u : Operation) (p : Lane) :=
  takeBit (u = .leaves ∧ (p = .b ∨ p = .c))

def ratio (u : Operation) (p : Lane) :=
  (3/4 : ℚ)^far u p * (1/2 : ℚ)^unitBC u p

private theorem tally (u : Operation) (p : Lane) (h : u.agrees p) :
    far u p ≤ u.directHits p ∧ far u p ≤ u.skipBit p .d ∧
    u.skipBit p .d ≤ far u p + u.linked p ∧
    u.directHits p ≤ takeBit (u.fresh=true) + far u p + unitBC u p := by
  revert h
  cases u <;> cases p <;> decide

private theorem narrow (r : Run) (h : (r.atSlot 0).central = true) :
    r.wide = false := by
  cases r <;> try rfl
  simp only [Run.atSlot] at h
  split at h <;> contradiction

private theorem singleReturn (early : s ≤ 28) (r : Run) (vs : List Visit) (p : Lane)
    (ne : r ≠ .dark) (h : (view r vs).agrees p) :
    rreturnRate s (runTag s r) p ≤ returnRate s p * ratio (view r vs) p := by
  have lim : 10 ≤ 44-(s+4) := by omega
  have ns : s ≠ 32 := by omega
  have lag : directLag (s+4) = 9 := by unfold directLag; omega
  have a : releaseLag 1 (s+4) = 10 := by
    unfold releaseLag releaseGap
    rw [if_pos (by decide)]
    omega
  have b : releaseLag 2 (s+4) = 9 := by
    unfold releaseLag releaseGap
    rw [if_neg (by decide)]
    omega
  simp only [view, if_neg ne] at h ⊢
  by_cases endLive : (r.atSlot 3).live = true
  · have tag : runTag s r = none := by simp [runTag, endLive]
    rw [tag, rreturnRate]
    suffices e : ratio (if (r.atSlot 0).central then
          if (r.atSlot 3).live then .follows else .leaves
        else if (r.atSlot 3).live then .joins else .arrives) p = 1 by
      rw [e, mul_one]
    simp only [if_pos endLive] at h ⊢
    split_ifs at h ⊢ <;> cases p <;> revert h <;> decide +kernel
  have tag : runTag s r = some (if r.wide then 2 else 1) := by
    simp [runTag, ns, endLive, Choice.radius]
  rw [tag, rreturnRate, returnRate, lag]
  simp only [if_neg endLive] at h ⊢
  by_cases init : (r.atSlot 0).central = true
  · simp only [if_pos init, narrow r init, Bool.false_eq_true, if_false, a] at h ⊢
    cases p <;> revert h <;> decide +kernel
  simp only [if_neg init] at h ⊢
  cases r.wide <;> simp only [Bool.false_eq_true, if_false, if_true, a, b] <;>
    cases p <;> revert h <;> decide +kernel

theorem single (early : s ≤ 28) (r : Run) (vs : List Visit) (p : Lane)
    (h : (view r vs).agrees p) :
    roneRate s r vs p ≤ oneRate s r vs p * ratio (view r vs) p := by
  by_cases ne : r = .dark
  · have e : ratio (view r vs) p = 1 := by
      subst r
      cases vs with
      | nil => cases p <;> decide +kernel
      | cons u us =>
        simp only [view, if_true]
        split <;> cases p <;> decide +kernel
    rw [e, mul_one]
    subst r
    cases vs <;> exact le_rfl
  simp only [roneRate, oneRate, if_neg ne, rrunRate, runRate, mul_assoc]
  exact mul_le_mul_of_nonneg_left (singleReturn early r vs p ne h) (by positivity)

theorem last (r : Run) (vs : List Visit) (p : Lane) :
    roneRate 32 r vs p = oneRate 32 r vs p := by
  unfold roneRate oneRate
  split
  · cases vs <;> rfl
  · have tag : runTag 32 r = none := if_pos (Or.inl rfl)
    rw [rrunRate, tag]
    rfl

variable {I : Type} [Fintype I]

theorem ratioBound (o : I → Operation) (p : I → Lane) (h : ∀ i, (o i).agrees (p i)) :
    (∏ i, ratio (o i) (p i)) ≤
      returnFactor (∑ i, (o i).directHits (p i)) (∑ i, takeBit ((o i).fresh=true))
        (∑ i, (o i).linked (p i)) (taken o p .d) := by
  have h1 := sum_le_sum (s := univ) (fun i _ => (tally _ _ (h i)).1)
  have h2 := sum_le_sum (s := univ) (fun i _ => (tally _ _ (h i)).2.1)
  have h3 := sum_le_sum (s := univ) (fun i _ => (tally _ _ (h i)).2.2.1)
  have h4 := sum_le_sum (s := univ) (fun i _ => (tally _ _ (h i)).2.2.2)
  simp only [sum_add_distrib] at h3 h4
  simp only [ratio, prod_mul_distrib, prod_pow_eq_pow_sum, taken]
  refine le_trans ?_ (returnRatioBound (z := ∑ i, far (o i) (p i)) (by omega) (by omega))
  unfold returnRatio
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

open Colors

/-- Charge on a fixed leg with exactly the same mask and rank mass as Leg.cost. -/
def revised (g s : ℕ) (u : Leg n) :=
  chargeList s u.mask u.row *
    (∏ i, roneRate s (u.run i) (u.visits g s i) (u.next i)) * u.rankMass s

/-- Keep the D count b.k separate from b.r until after the comparison. -/
def gain (g s : ℕ) (b : Bin n) :=
  let w := b.Y.stat g s b.M
  if s = 32 then (1:ℚ) else
    returnFactor (b.j + (b.r + b.k) - w.returns) w.fresh w.returns b.k

theorem gainNN (g s : ℕ) (b : Bin n) : 0 ≤ gain g s b := by
  unfold gain
  dsimp only
  split
  · exact zero_le_one
  exact returnFactorNonneg ..

theorem leg (g : ℕ) (u : Leg n) (date : s ≤ 28 ∨ s = 32)
    (ok : ∀ i, (u.kinds g s i).agrees (u.next i)) :
    revised g s u ≤ u.cost g s * gain g s (groupOf g s u) := by
  rcases date with early | rfl
  · let o := u.kinds g s
    let p := u.next
    have bound : (∏ i, ratio (o i) (p i)) ≤ gain g s (groupOf g s u) := by
      have e := ratioBound o p ok
      rw [hitCount o p ok, ← markerCard o p] at e
      simp only [gain, if_neg (by omega : s ≠ 32)]
      exact e
    have rank : 0 ≤ u.rankMass s := by
      unfold Leg.rankMass
      split
      · unfold avg
        exact div_nonneg (sum_nonneg fun _ _ => by unfold Contacts.Masks.ind; split <;> norm_num)
          (Nat.cast_nonneg _)
      exact le_rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (Leg.costNN g s u))
    have e := prod_le_prod (s := univ)
      (fun i _ => roneNN s (u.run i) (u.visits g s i) (p i))
      (fun i _ => single early (u.run i) (u.visits g s i) (p i) (ok i))
    rw [prod_mul_distrib] at e
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left e (Leg.chargeNN s u.mask u.row)) rank).trans (le_of_eq ?_)
    change _ = (chargeList s u.mask u.row *
      (∏ i, oneRate s (u.run i) (u.visits g s i) (p i)) * u.rankMass s) *
      ∏ i, ratio (view (u.run i) (u.visits g s i)) (p i)
    ring
  · simp only [revised, Leg.cost, last, gain, if_true, mul_one, le_refl]

/-- Revised version of Colors.massOf on the very same fiber. In particular
the admissibility, factorial scale, successor census and binomial factors
are unchanged. The gain is applied before merging the C and D columns. -/
theorem binCharge {g : ℕ} {b : Bin n} {z : Lanes n} {U : Finset (Leg n)}
    (date : s ≤ 28 ∨ s = 32) (T : Table) (nonneg : good T)
    (same : ∀ u ∈ U, groupOf g s u = b)
    (start : ∀ u ∈ U, u.source g s = z)
    (ok : ∀ u ∈ U, ∀ i, (u.kinds g s i).agrees (u.next i)) (has : U.Nonempty) :
    ∑ u ∈ U, revised g s u * ((Colors.scale (census u.next) : ℚ) * T (census u.next)) ≤
      b.normalized g s * gain g s b * T b.P := by
  have old := massOf (by omega : s+4 ≤ 36) T nonneg same start ok has
  rw [mul_right_comm (b.normalized g s)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right old (gainNN g s b))
  rw [sum_mul]
  refine sum_le_sum fun u hu => ?_
  rw [mul_right_comm (u.cost g s)]
  have le := leg g u date (ok u hu)
  rw [same u hu] at le
  exact mul_le_mul_of_nonneg_right le (mul_nonneg (Nat.cast_nonneg _) (nonneg _))

#print axioms leg
#print axioms binCharge
#print axioms single
#print axioms last
#print axioms ratioBound
end Coins.Account.ReturnCharge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
