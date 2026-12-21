import Uniform2754IncompleteD1QuietScale
import Uniform2754IncompleteD1QuietCarry
import Uniform2754IncompleteD1QuietEnds
import Uniform2754IncompleteD1RankOracle
import Uniform2754IncompleteD1FamilyFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem quietQuoteEq {k b x n t : ℕ} {xs : List ℕ} (h : QuietCarry k b x n xs) (ht : t ≤ 3) :
    quietQuote t k b x n = rankPrice t true (quietActive k (quietBit t k b k) ++ xs) := by
  rw [markPricePerm (h.finish t),←rankAtKeyEq (by omega : t < 32),rankAtKey]
  have hd : priceDate t = t := by simp [priceDate,show ¬ 8 ≤ t by omega]
  simp only [hd,Nat.div_eq_of_lt (by omega : t < 4),Nat.mod_eq_of_lt (by omega : t < 4),
    if_true,quietQuote]

theorem quietValueEq {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    (last : r.last ≤ 3) (z : ℕ × ℕ) {c : ℕ} (hc : 0 < c)
    {t d k b x n : ℕ} {xs : List ℕ} (carry : QuietCarry k b x n xs)
    (hk : k ≤ 28) (pos : 0 < t) (endDate : t+d = r.last) :
    unrestricted rankPrice r z (d+1) (quietState c k b xs) =
      (quietTail d t k b x n : ℚ) / 2^quietExponent d *
        (if (c,1) = z then 1 else 0) := by
  induction d generalizing t k b x n xs with
  | zero =>
    have ht : t = r.last := by omega
    subst t
    rw [unrestricted,unrestricted,Nat.sub_zero,quietFinal last pos _ _ _ _ hc,quietTail,
      show quietExponent 0 = 48+28 by decide,quietScale _ _ _ hk,quietQuoteEq carry last,
      Nat.add_comm 48 k]
  | succ d ih =>
    rw [unrestricted,show r.last-(d+1) = t by omega,
      quietFlow lo hi last pos (by omega : t < r.last),quietTail]
    by_cases empty : k = 0
    · simp [empty]
    rw [if_neg empty,if_neg empty]
    apply quietMix k d hk
    intro i hi
    exact ih (carry.next t hi) (hi.trans hk) (by omega) (by omega)

#print axioms quietQuoteEq
#print axioms quietValueEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
