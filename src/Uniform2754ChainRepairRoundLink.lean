import Uniform2754ChainRepairRoundCore
import Uniform2754ChainRepairPairInt

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded

set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option Elab.async false

noncomputable def catalogue : Banks := ⟨Visits.Data.book, Visits.Data.lane⟩

theorem maxEq : Banks.maxN = Integers.maxN := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih => rw [Banks.maxN, Integers.maxN, ih]

theorem priceEq : catalogue.totalPrice = Integers.totalPrice := by
  have d : Banks.direct = Integers.direct := by
    funext x k V
    cases x with
    | none =>
      funext i m
      unfold Banks.direct Integers.direct Banks.envelope Integers.envelope
      rw [maxEq]
      rfl
    | some => rfl
  unfold Banks.totalPrice Integers.totalPrice
  rw [d]
  rfl

theorem finishEq : catalogue.finish = Integers.finish := by
  unfold Banks.finish Integers.finish Banks.exactEnd Integers.exactEnd
    Banks.allTop Integers.allTop
  rw [priceEq, maxEq]
  rfl

theorem backEq : catalogue.back = Integers.back := by
  unfold Banks.back Integers.back
  rw [finishEq]
  rfl

theorem nextEq : catalogue.next = Integers.next := by
  unfold Banks.next Integers.next
  rw [finishEq]

theorem convert40 (Y : Profile)
    (h : ∀ i l, i+l ≤ 77 → ∀ m, m ≤ 4 → total (catalogue.back m) i l ≤ Y i l m) :
    Integers.upper40 Y 77 := by
  rw [backEq] at h
  exact h

theorem convert36 (Y : Profile) (E : Sheet)
    (h : ∀ i l, i+l ≤ 77 → total (catalogue.next Y) i l ≤ E i l) :
    Integers.upper36 Y E 77 := by
  rw [nextEq] at h
  exact h

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
