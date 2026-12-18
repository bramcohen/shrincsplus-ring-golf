import Uniform2754PairedHighEnvelope
import Uniform2754PairedHighFirst
namespace Alias29.PairLite.Tape
open Integer
def envelope (A : Cells) (u q D : ℕ) : ℕ → Rates
  | 0 => finish q
  | n+1 => step A (firstWidth u (10-n)) (10-n) q D (envelope A u q D n)
def atStep (A : Cells) (u q D b : ℕ) := envelope A u q D (11-b)
theorem advance (A : Cells) (u q D b : ℕ) (hb : b < 11) : atStep A u q D b =
    step A (firstWidth u b) b q D (atStep A u q D (b+1)) := by
  rw [atStep,atStep,show 11-b=11-(b+1)+1 by omega,envelope,show 10-(11-(b+1))=b by omega]
theorem nineShared (A : Cells) (u v q D n : ℕ) (h : n ≤ 9) :
    envelope A u q D n = envelope A v q D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [envelope,envelope,ih (by omega)]
    simp only [firstWidth,if_neg (show ¬10-n≤1 by omega)]
end Alias29.PairLite.Tape

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
theorem sharedRoll (u q D : ℕ) (hu : Width u) :
    EnvelopeRoll u q (2^192) 6 D 7 (fun b => unpackBill (Tape.atStep registered u q D b)) := by
  constructor
  · intro w i j v hv a
    apply le_trans (endChecked q _ (by positivity) w i j v hv)
    apply mul_le_mul_of_nonneg_right _ (by unfold totalDen baseEnd;positivity)
    exact Int.ofNat_le.mpr (guardLe q v hv a.2.1 w i j)
  intro b hb wide i j v hv a
  let r := Integer.firstWidth u b
  let nxt := Tape.atStep registered u q D (b+1)
  have hr : Width r := firstValid hu b
  cases wide
  · apply fusedLe r b q (2^192) _ _ _ v i j _ 7 (validUnit hr hb).1
    apply le_trans (priceLocal registered registered_ok nxt r b q D v i j hr hb hv a.2.1)
    apply Nat.mul_le_mul_right
    rw [Tape.advance _ _ _ _ _ hb]
    exact guardedLe (Tape.step registered r b q D nxt) false i j v.k
      (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz)
  apply le_trans (broadRow (flatTape nxt) r b q (2^192) 6 D 7 i j v)
  rw [bill,flatTape (Tape.atStep registered u q D b) i j v]
  have hk : v.k ≤ q := by have := hv.2.2.2; omega
  apply fusedLe r b q (2^192) 2048 _ _ (origin v.k) i j _ 7 (by decide)
  apply le_trans (priceWide registered registered_ok nxt r b q D i j v.k hk)
  apply Nat.mul_le_mul_right
  rw [Tape.advance _ _ _ _ _ hb]
  exact guardedLe (Tape.step registered r b q D nxt) true i j v.k 0 0 0

open Uniform2754.PairedHigh
def CommonCover (k : Fin 3) (q D : ℕ) (xs : List ℕ) : Prop :=
  ∀ n, n ≤ q → ∀ f, f ≤ 1 →
    Tape.charge registered (Event.width k) 0 (Tape.atStep registered (Event.width k) q D 1)
      false false f n 0 0 0 0 ≤ xs.getD n 0
theorem byCommon {k : Fin 3} {q D a : ℕ} {xs : List ℕ} (hd : 0 < D)
    (h : CommonCover k q D xs)
    (bound : Uniform2754.PairedHigh.initial (Event.width k) q xs ≤ a * (Event.width k)^q) :
    HighRow.Upper k q a := by
  have hu : 1 < Event.width k := by
    have v := widthOK k
    rcases v with v|v|v <;> omega
  apply viaEnvelope k (sharedRoll _ q D (widthOK k))
  have z := (initialLe hu hd h).trans bound
  simp only [Tape.start,seriesAcc,chooseEq] at z
  rw [Tape.advance _ _ _ _ 0 (by decide)]
  exact z
#print axioms byCommon
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
