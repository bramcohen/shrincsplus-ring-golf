import Uniform2754ChainRepairRoundRegular
import Uniform2754ChainRepairRoundLink
import Uniform2754ChainRepairBillsInt
import Uniform2754HighSourceOrbitLimits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
open Reentry.Partial Reentry.Partial.Flex
set_option maxHeartbeats 600000
set_option maxRecDepth 18000
set_option Elab.async false

noncomputable section

def demands (q z s : Nat) : Goals :=
  fun d => Wide.demand q z s d (Wide.Repair.cut s d)

theorem four {f g : Goals} (h : f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3) :
    f = g := by
  funext d
  fin_cases d
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem descendEq (s q z b r : Nat) :
    descendInt s (demands q z s) b r = Integers.descendInt s q z b r := by
  funext ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    funext a j l
    rw [descendInt, Integers.descendInt, ih]
    rfl

theorem factorEq (s q z : Nat) :
    factor s (demands q z s) = Integers.factor s q z := by
  funext a m b r
  unfold factor Integers.factor
  rw [descendEq]
  rfl

theorem fallingEq : falling = Nat.descFactorial := by
  funext n j
  induction j with
  | zero => rfl
  | succ j ih => rw [falling, Nat.descFactorial, ih]

theorem bundleEq : bundle = Integers.bundle := by
  unfold bundle Integers.bundle minor Integers.minor shift Integers.shift
  rw [fallingEq]
  rfl

theorem tabEq (n : Nat) (j : Fin 11) (q z : Nat) (X : Sheet) :
    catalogue.tab n j (demands q z (4*j.val)) X = Integers.tab n j q z X := by
  unfold Banks.tab Integers.tab Banks.small Integers.small individual Integers.individual
    large Integers.large maxBill Integers.maxBill maxStore Integers.maxStore
  simp only [priceEq, bundleEq, maxEq, factorEq]
  rfl

theorem good {q z : Nat} {g32 g28 : Goals} {Y : Profile} {E F H : Sheet}
    {v w : Nat → Nat} (a : Integers.upper40 Y 77) (b : Integers.upper36 Y E 77)
    (u : q ≤ 77) (e : g32 = demands q z 32) (f : g28 = demands q z 28)
    (c : ∀ k h, k+h ≤ q → total (catalogue.tab q 8 g32 E) k h ≤ F k h)
    (d : ∀ k h, k+h ≤ q → total (catalogue.tab q 7 g28 F) k h ≤ H k h)
    (x : ∀ i, i ≤ q → alloc F i ≤ v i) (y : ∀ i, i ≤ q → alloc H i ≤ w i) :
    Integers.Good q z ⟨Y, E, F, H, v, w⟩ := by
  subst g32 g28
  have pe : catalogue.tab q 8 (demands q z 32) E = Integers.tab q 8 q z E :=
    tabEq q 8 q z E
  have pf : catalogue.tab q 7 (demands q z 28) F = Integers.tab q 7 q z F :=
    tabEq q 7 q z F
  rw [pe] at c
  rw [pf] at d
  exact ⟨fun i l h => a i l (Nat.le_trans h u),
         fun i l h => b i l (Nat.le_trans h u), c, d, x, y⟩

end

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
