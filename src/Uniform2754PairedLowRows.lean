import Uniform2754PairedHigh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Batch Paths RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace LowRow
/-- The same exact quotes can use any verified upper integer at this endpoint. -/
def Upper (k : Fin 3) (q a : ℕ) : Prop :=
  ∃ Q : Quotes (Fin q), Rows (Event.width k) Q ∧
    normalized (Event.width k) false Q ≤ a / (2:ℚ)^192

variable {q blast burst cut a : ℕ} {B : Pricing}
theorem byRoll (k : Fin 3) (h : Roll (Event.width k) q (2^192) blast burst cut B)
    (p : firstSum (Event.width k) q false (B 0 false) ≤ a * (Event.width k)^q) :
    Upper k q a := by
  have t := exactProof (H:=Fin q) (Event.width k)
  refine ⟨exactFee _,⟨fun _ _ _ _ => t.zero ..,fun _ l _ _ _ _ => t.step _ l _ _ _⟩,
    (h.scalar (widthOK k) (by positivity) false).trans ?_⟩
  have y : 0 < Event.width k := by
    have z := widthOK k
    rcases z with z|z|z <;> omega
  have e : starting (Event.width k) q false (bill (2^192) (B 0 false)) =
      (firstSum (Event.width k) q false (B 0 false):ℚ) / (Event.width k:ℚ)^q / (2:ℚ)^192 := by
    simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast p

theorem byTape (k : Fin 3) (D : ℕ)
    (h : Tape.result registered (Event.width k) q D false ≤ a * (Event.width k)^q) :
    Upper k q a := by
  apply byRoll k ((compact registered registered_ok _ q D (widthOK k)).roll (widthOK k))
  simp only [Tape.result,Tape.start,seriesAcc,chooseEq] at h
  exact h

theorem bySlices (k : Fin 3) {T : ℕ → Tape.Rates} {D : ℕ}
    (s : Slices registered (Event.width k) q D T)
    (h : Tape.start (Event.width k) q false (T 0) ≤ a * (Event.width k)^q) :
    Upper k q a := by
  apply byRoll k ((s.compact registered_ok (widthOK k)).roll (widthOK k))
  simp only [Tape.start,seriesAcc,chooseEq] at h
  exact h

abbrev Table := ℕ → ℕ → ℕ
def quoted (p : Table) : RawRates := fun k q =>
  Load.unitCap k * (p k.val q / (2:ℚ)^192)
def Certified (p : Table) : Prop :=
  ∀ k (i : Fin 28), Upper k (i.val+1) (p k.val (i.val+1))

theorem charge {p : Table} (h : Certified p) :
    smallBill pairedRate ≤ smallBill (quoted p) := by
  apply tableMono
  intro k i
  obtain ⟨Q,t,b⟩ := h k i
  have le := limit k _ false Q t
  simp only [Bool.false_eq_true,if_false,add_zero] at le
  exact le.trans (mul_le_mul_of_nonneg_left b (Load.capPos _))

def Needs (k : Fin 3) (q : ℕ) := 5 ≤ q ∧ (k ≠ 0 ∨ q ≠ 5)
instance (k : Fin 3) (q : ℕ) : Decidable (Needs k q) := by unfold Needs;infer_instance
theorem existing (k : Fin 3) (q : ℕ) (hq : 0<q) (h : ¬ Needs k q) :
    Upper k q (Capped.proposed k.val q) := by
  unfold Needs at h
  change Capped.Checked k q false
  by_cases b : q<5
  · interval_cases q
    · exact Capped.singleChecked k
    · exact Capped.checkedSmall2 k
    · exact Capped.checkedSmall3 k
    · exact Capped.checkedSmall4 k
  have e : k=0 ∧ q=5 := by omega
  rw [e.1,e.2]
  exact JoinedPrices.fifth
#print axioms byTape
#print axioms charge
#print axioms existing
end LowRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
