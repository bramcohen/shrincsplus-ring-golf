import Uniform2754CompleteMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

/-- Only rows through the current physical load are needed. -/
structure Steps (n s : ℕ) (L : ℕ → Rolling.Step) (T : ℕ → Rolling.Table) : Prop where
  last : ∀ p : Rolling.Census, p.load ≤ n → endTable p ≤ T 36 p
  step : ∀ d, s ≤ d → d < 36 → d%4 = 0 → ∀ p : Rolling.Census, p.load ≤ n →
    Rolling.roll (L d) (T (d+4)) p ≤ T d p

variable {L : ℕ → Rolling.Step} {T : ℕ → Rolling.Table}

theorem Steps.cap (h : Steps n s L T) (d : ℕ) (lo : s ≤ d) (hi : d ≤ 36)
    (four : d%4=0) (p : Rolling.Census) (hp : p.load ≤ n) : rolled L d p ≤ T d p := by
  by_cases e : d=36
  · rw [e,rolledEnd]
    exact h.last p hp
  rw [rolledStep L (by omega : d < 36)]
  exact (Rolling.rollMono (L d) (U:=T (d+4)) p (fun z _ l =>
    h.cap (d+4) (by omega) (by omega) (by omega) z (l.trans hp))).trans
    (h.step d lo (by omega) four p hp)
termination_by 36-d

theorem bumped (p : Rolling.Census) (l : Lane) (hl : l ∈ occupiedStates) :
    (bump l p).load = p.load + 1 := by
  cases l <;> simp [bump,takeBit,Rolling.Census.load,occupiedStates] at hl ⊢ <;> omega

def iter : ℕ → Rolling.Table → Rolling.Table
  | 0,F => F
  | k+1,F => rise (iter k F)

theorem iterRise (k : ℕ) (F : Rolling.Table) :
    iter k (rise F) = iter (k+1) F := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg rise ih

theorem iterZero (k : ℕ) (F : Rolling.Table) :
    degreeRate k F = iter k F ⟨0,0,0,0,0⟩ := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => rw [degreeRate,ih,iterRise]

/-- One addition per active status suffices to extend the degree curve. -/
structure Curve (n : ℕ) (F : Rolling.Table) (A : ℕ → Rolling.Table) : Prop where
  base : ∀ p : Rolling.Census, p.load ≤ n → F p ≤ A 0 p
  next : ∀ k, ∀ p : Rolling.Census, p.load + (k+1) ≤ n →
    (∑ l ∈ occupiedStates, A k (bump l p)) ≤ A (k+1) p

theorem Curve.cap {F : Rolling.Table} {A : ℕ → Rolling.Table} (c : Curve n F A)
    (k : ℕ) (p : Rolling.Census) (h : p.load + k ≤ n) : iter k F p ≤ A k p := by
  induction k generalizing p with
  | zero => exact c.base p h
  | succ k ih =>
    refine le_trans ?_ (c.next k p h)
    rw [iter,rise]
    apply sum_le_sum
    intro l hl
    exact ih _ (by rw [bumped p l hl];omega)

theorem degreeCap (hs : s ≤ 36) (four : s%4=0) (h : Steps n s L T)
    {A : ℕ → Rolling.Table} (c : Curve n (fun p => (Colors.scale p : ℚ) * T s p) A)
    (k : ℕ) (hk : k ≤ n) :
    degreeRate k (rawTable s L) ≤ A k ⟨0,0,0,0,0⟩ := by
  have r : Curve n (rawTable s L) A := by
    refine ⟨fun p hp => le_trans ?_ (c.base p hp),c.next⟩
    exact mul_le_mul_of_nonneg_left (h.cap s le_rfl hs four p hp) (Nat.cast_nonneg _)
  rw [iterZero]
  exact r.cap _ _ (by simpa [Rolling.Census.load] using hk)

#print axioms degreeCap
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
