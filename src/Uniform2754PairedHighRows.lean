import Uniform2754PairedHigh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Batch Paths RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace HighRow
/-- The same exact quotes can use any verified upper integer at this endpoint. -/
def Upper (k : Fin 3) (q a : ℕ) : Prop :=
  ∃ Q : Quotes (Fin q), Rows (Event.width k) Q ∧
    normalized (Event.width k) true Q ≤ a / (2:ℚ)^192

variable {q blast burst cut a : ℕ} {B : Pricing}
theorem byRoll (k : Fin 3) (h : Roll (Event.width k) q (2^192) blast burst cut B)
    (p : firstSum (Event.width k) q true (B 0 false) ≤ a * (Event.width k)^q) :
    Upper k q a := by
  have t := exactProof (H:=Fin q) (Event.width k)
  refine ⟨exactFee _,⟨fun _ _ _ _ => t.zero ..,fun _ l _ _ _ _ => t.step _ l _ _ _⟩,
    (h.scalar (widthOK k) (by positivity) true).trans ?_⟩
  have y : 0 < Event.width k := by
    have z := widthOK k
    rcases z with z|z|z <;> omega
  have e : starting (Event.width k) q true (bill (2^192) (B 0 false)) =
      (firstSum (Event.width k) q true (B 0 false):ℚ) / (Event.width k:ℚ)^q / (2:ℚ)^192 := by
    simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast p

theorem byTape (k : Fin 3) (D : ℕ)
    (h : Tape.result registered (Event.width k) q D true ≤ a * (Event.width k)^q) :
    Upper k q a := by
  apply byRoll k ((compact registered registered_ok _ q D (widthOK k)).roll (widthOK k))
  simp only [Tape.result,Tape.start,seriesAcc,chooseEq] at h
  exact h

theorem bySlices (k : Fin 3) {T : ℕ → Tape.Rates} {D : ℕ}
    (s : Slices registered (Event.width k) q D T)
    (h : Tape.start (Event.width k) q true (T 0) ≤ a * (Event.width k)^q) :
    Upper k q a := by
  apply byRoll k ((s.compact registered_ok (widthOK k)).roll (widthOK k))
  simp only [Tape.start,seriesAcc,chooseEq] at h
  exact h

abbrev Table := ℕ → ℕ → ℕ
def quoted (p : Table) : RawRates := fun k q =>
  Load.unitCap k * (p k.val (tierAt k q) / (2:ℚ)^192)
def Certified (p : Table) : Prop :=
  ∀ k q, q ∈ JoinedPrices.endpoints k → Upper k q (p k.val q)

theorem charge {p : Table} (h : Certified p) :
    largeBill (during bothRate) ≤ largeBill (during (quoted p)) := by
  apply largeMonotone
  intro k q l _
  unfold during
  split
  · rename_i u
    obtain ⟨a,_,c⟩ := tiers k q l u
    obtain ⟨Q,t,b⟩ := h k _ (JoinedPrices.member k _ c)
    exact (tier k q a).trans ((limit k _ true Q t).trans
      (mul_le_mul_of_nonneg_left b (Load.capPos _)))
  exact le_rfl

theorem old {p : Table} (h : Certified p)
    (b : ∀ k : Fin 3, ∀ q, q ∈ JoinedPrices.endpoints k → p k.val q ≤ Capped.proposed k.val q) :
    Uniform2754.PairedHigh.Endpoints := by
  intro k q l
  obtain ⟨Q,t,r⟩ := h k q l
  exact ⟨Q,t,r.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (b k q l)) (by positivity))⟩
#print axioms byTape
#print axioms bySlices
#print axioms charge
end HighRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
