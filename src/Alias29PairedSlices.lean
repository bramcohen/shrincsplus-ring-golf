import Alias29ContactsPairTapeCompose
import Alias29ContactsPairTapeProof
import Alias29ContactsPairTapeQuickEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000

/-- Each word may use an independent upper table for its continuation. -/
structure Slices (A : Lookup) (u q D : ℕ) (B : ℕ → Tape.Rates) : Prop where
  terminal : B 11 = Tape.finish q
  localRow : ∀ b, b < 11 → ∀ i j v, validState v q → active 6 b false v →
    (if b = 0 then Tape.short else Tape.bundle) A u b q D (B (b+1))
      (Tape.flag i j) v.k (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz)
      ≤ unpackBill (B b) false i j v
  broadRow : ∀ b, b < 11 → ∀ i j k, k ≤ q →
    Tape.broad A u b q (B (b+1)) (Tape.flag i j) k ≤ unpackBill (B b) true i j (origin k)

variable {A : Lookup} {u q D : ℕ} {B : ℕ → Tape.Rates}
theorem Slices.compact (s : Slices A u q D B) (h : Complete A) (hu : Width u) :
    Compact u q (2^192) 6 D 7 (fun b => unpackBill (B b)) := by
  constructor
  · exact fun _ _ => flatTape _
  · intro w i j v hv a
    apply le_trans (endChecked q _ (by positivity) w i j v hv)
    apply mul_le_mul_of_nonneg_right _ (by unfold totalDen baseEnd; positivity)
    rw [s.terminal]
    exact Int.ofNat_le.mpr (guardLe q v hv a.2.1 w i j)
  · intro b hb i j v hv a
    apply le_trans (priceLocal A h (B (b+1)) u b q D v i j hu hb hv a.2.1)
    apply Nat.mul_le_mul_right
    have r := s.localRow b hb i j v hv a
    split at r
    · simpa only [Tape.short, Tape.price, Tape.skipEq] using r
    · rw [bundleEq A _ _ _ _ _ _ _ hv a.2.1] at r
      exact r
  · intro b hb i j k hk
    exact (priceWide A h (B (b+1)) u b q D i j k hk).trans
      (Nat.mul_le_mul_right _ (s.broadRow b hb i j k hk))

theorem Slices.checked (k : Fin 3) (seen : Bool) (s : Slices A (Event.width k) q D B)
    (h : Complete A)
    (y : Tape.start (Event.width k) q seen (B 0) ≤ Capped.proposed k.val q * (Event.width k)^q) :
    Capped.Checked k q seen := by
  apply Capped.finish k seen (s.compact h (widthOK k))
  simp only [Tape.start,seriesAcc,chooseEq] at y
  exact y
#print axioms Slices.checked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
