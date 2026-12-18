import Uniform2754PairedHighMenu
import Uniform2754PairedHighFast
import Alias29PairedSlices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

/-- Only the nine common stages use the fixed 16 envelope.
    Price lookup and broad continuations are independent checks. -/
structure CommonSlices (u q D : ℕ) (B : ℕ → Tape.Rates) : Prop where
  terminal : B 11 = Tape.finish q
  first : B 0 = Tape.step registered u 0 q D (B 1)
  localRow : ∀ b, 0 < b → b < 11 → ∀ f k x y z, f < 3 → k < 6 → x < 9 →
      y < (if b ≤ 1 then 1 else 9) → z < (if b ≤ 2 then 1 else 9) →
      Tape.joined registered (Integer.firstWidth u b) b q D (B (b+1)) f k x y z ≤
        B b false f k x y z
  broadCheck : ∀ b, 0 < b → b < 11 → ∀ f k, f < 3 → k ≤ q →
      Tape.P2.fastBroad (Integer.firstWidth u b) b q (B (b+1)) f k ≤ B b true f k 0 0 0

variable {u q D : ℕ} {B : ℕ → Tape.Rates}
theorem CommonSlices.roll (h : CommonSlices u q D B) (hu : Width u) :
    EnvelopeRoll u q (2^192) 6 D 7 (fun b => unpackBill (B b)) := by
  constructor
  · intro w i j v hv a
    apply le_trans (endChecked q _ (by positivity) w i j v hv)
    apply mul_le_mul_of_nonneg_right _ (by unfold totalDen baseEnd;positivity)
    rw [h.terminal]
    exact Int.ofNat_le.mpr (guardLe q v hv a.2.1 w i j)
  intro b hb wide i j v hv a
  let r := Integer.firstWidth u b
  let nxt := B (b+1)
  have hr : Width r := firstValid hu b
  have hf : Tape.flag i j < 3 := by cases i <;> cases j <;> decide
  cases wide
  · apply fusedLe r b q (2^192) _ _ _ v i j _ 7 (validUnit hr hb).1
    apply le_trans (priceLocal registered registered_ok nxt r b q D v i j hr hb hv a.2.1)
    apply Nat.mul_le_mul_right
    apply le_trans _ (guardedLe (B b) false i j v.k
      (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz))
    by_cases t : b = 0
    · subst b; rw [h.first]; exact le_rfl
    have x := (keyTag hv.1 (congrArg Window.tx a.2.1)).2.2
    have y := (keyTag hv.2.1 (congrArg Window.ty a.2.1)).2.2
    have z := (keyTag hv.2.2.1 (congrArg Window.tz a.2.1)).2.2
    have hk : v.k < 6 := by simpa [t] using a.2.2
    rw [← bundleEq registered _ _ _ _ _ _ _ hv a.2.1, ← joinedEq registered registered_ok]
    apply h.localRow b (by omega) hb _ _ _ _ _ hf hk x
    · split
      · rename_i e; simp [classCode,a.1.2.1 e]
      exact y
    · split
      · rename_i e; simp [classCode,a.1.2.2 e]
      exact z
  apply le_trans (broadRow (flatTape nxt) r b q (2^192) 6 D 7 i j v)
  rw [bill,flatTape (B b) i j v]
  have hk : v.k ≤ q := by have := hv.2.2.2; omega
  apply fusedLe r b q (2^192) 2048 _ _ (origin v.k) i j _ 7 (by decide)
  apply le_trans (priceWide registered registered_ok nxt r b q D i j v.k hk)
  apply Nat.mul_le_mul_right
  apply le_trans _ (guardedLe (B b) true i j v.k 0 0 0)
  by_cases t : b = 0
  · subst b; rw [h.first]; exact le_rfl
  rw [← Tape.P2.fastBroadEq]
  exact h.broadCheck b (by omega) hb _ _ hf hk

open Uniform2754.PairedHigh
theorem bySlices {k : Fin 3} {a : ℕ} {xs : List ℕ} (hd : 0 < D)
    (h : CommonSlices (Event.width k) q D B)
    (entry : ∀ n, n ≤ q → ∀ f, f ≤ 1 →
      Tape.charge registered (Event.width k) 0 (B 1) false false f n 0 0 0 0 ≤ xs.getD n 0)
    (bound : Uniform2754.PairedHigh.initial (Event.width k) q xs ≤ a * (Event.width k)^q) :
    HighRow.Upper k q a := by
  have hu : 1 < Event.width k := by
    have v := widthOK k
    rcases v with v|v|v <;> omega
  apply viaEnvelope k (h.roll (widthOK k))
  have z := (initialLe hu hd entry).trans bound
  simp only [Tape.start,seriesAcc,chooseEq] at z
  rw [h.first]
  exact z
#print axioms bySlices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
