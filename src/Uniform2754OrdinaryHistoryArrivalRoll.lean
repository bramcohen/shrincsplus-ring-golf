import Uniform2754OrdinaryHistoryArrivalLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial.Flex.Wide.History2754
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u k : ℕ} {b : Fin 11} {B z : ℚ}
    {Y : Bits 4 → Cut.Bill H}

def clippedRoll (u : ℕ) (b : Fin 11) (Y : Bits 4 → Cut.Bill H) (k : ℕ) (z B : ℚ) :
    ℕ → Paired.Local H
  | 0 => fun i _ g => avg fun f => Y f i g
  | a+1 => fun i s g =>
    let c := b.val-(a+1)
    (avg fun f => keepFee u c k (stencil c f) defer
      (fun _ => clippedRoll u b Y k z B a) i s g) + (9^a*B)*multiplier z k

theorem rollCap (hu : Width u) (hq : Fintype.card H ≤ 28) (hB : 0 ≤ B)
    (exit : ∀ i g,domain b.val g → (avg fun f => Y f i g) ≤ B)
    (a : ℕ) (ha : a ≤ b.val) (i s : Bool) (g : H → Status) (h : domain (b.val-a) g) :
    roll u b Y a i s g ≤ 9^a * B := by
  induction a generalizing i s g with
  | zero => simpa [roll] using exit i g h
  | succ a ih =>
    rw [roll]
    have nn : 0 ≤ 9^a*B := by positivity
    have cap (i s v) (r : domain (b.val-(a+1)+1) v) :
        roll u b Y a i s v ≤ 9^a * B := ih (by omega) i s v (by
      rw [show b.val-a=b.val-(a+1)+1 by omega];exact r)
    apply (avgMono (fun f => localCap hu hq h f i s nn cap)).trans
    rw [avgConst,pow_succ]
    exact le_of_eq (by ring)

theorem rollBound (k : ℕ) (hz : 1 ≤ z)
    (hu : Width u) (hq : Fintype.card H ≤ 28) (hB : 0 ≤ B)
    (exit : ∀ i g,domain b.val g → (avg fun f => Y f i g) ≤ B)
    (a : ℕ) (ha : a ≤ b.val) (i s : Bool) (g : H → Status) (h : domain (b.val-a) g) :
    roll u b Y a i s g ≤ clippedRoll u b Y k z B a i s g := by
  induction a generalizing i s g with
  | zero => exact le_rfl
  | succ a ih =>
    rw [roll,clippedRoll]
    have nn : 0 ≤ 9^a*B := by positivity
    have e : b.val-(a+1)+1=b.val-a := by omega
    have cap (i s v) (r : domain (b.val-(a+1)+1) v) :
        roll u b Y a i s v ≤ 9^a * B := rollCap hu hq hB exit a (by omega) i s v (e ▸ r)
    have le (i s v) (r : domain (b.val-(a+1)+1) v) :
        roll u b Y a i s v ≤ clippedRoll u b Y k z B a i s v := ih (by omega) i s v (e ▸ r)
    apply (avgMono (fun f => localStep k hz hu hq h f i s nn cap le)).trans
    rw [avgPlus,avgConst]

def clipped (u : ℕ) (b : Fin 11) (Y : Bits 4 → Cut.Bill H) (k : ℕ) (z B : ℚ) :=
  normalized u false (fun _ => clippedRoll u b Y k z B b.val)

theorem rawBound (k : ℕ) (hz : 1 ≤ z)
    (hu : Width u) (hq : Fintype.card H ≤ 28) (hB : 0 ≤ B)
    (exit : ∀ i g,domain b.val g → (avg fun f => Y f i g) ≤ B) :
    normalized u false (earlyRows u b Y) ≤ clipped u b Y k z B := by
  unfold clipped normalized numerator
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rollBound k hz hu hq hB exit b.val le_rfl
  intro j
  unfold rootGroup
  split <;> trivial

#print axioms rollCap
#print axioms rollBound
#print axioms rawBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
