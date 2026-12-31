import Uniform2754PairedHighCaps
import Uniform2754PairedHighStage
import Uniform2754PairedHighQ30EntryPacked2752
import Uniform2754PairedHighQ34EntryPacked2752
import Uniform2754PairedHighQ44EntryPacked2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
open Contacts Paired Paired.RapidRank _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2Kernel.Tile
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 42000

def FirstRow (k : Fin 3) (q : ℕ) (B : Tape.Rates) :=
  ∀ n, n ≤ q → ∀ f, f ≤ 1 →
    Tape.charge registered (Event.width k) 0 B false false f n 0 0 0 0 ≤ (startsAt k.val q).getD n 0

theorem firstBound {k : Fin 3} {q : ℕ} {B : Tape.Rates}
    (h : (List.range (q+1)).all (fun n => (List.range 2).all (fun f =>
      decide (Tape.sharing registered (Event.width k) 0 (Tape.memo B) false false f n 0 0 0 0 ≤
      (startsAt k.val q).getD n 0))) = true) : FirstRow k q B := by
  intro n hn f hf
  have a := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  have e := of_decide_eq_true (List.all_eq_true.mp a f (List.mem_range.mpr (by omega)))
  rw [sharingEq registered registered_ok,Tape.memoEq] at e
  exact e

def Flight (u q : ℕ) (X : Tape.Rates) :=
  ∃ B, CommonSlices u q (if q < 44 then 8 else 10) B ∧ B 1 = X

theorem first30u16 : FirstRow 0 30 Q30B1U16.sheetRates := firstBound Q30Entry.ok16
theorem first30u32 : FirstRow 1 30 Q30B1U32.sheetRates := firstBound Q30Entry.ok32
theorem first34u16 : FirstRow 0 34 Q34B1U16.sheetRates := firstBound Q34Entry.ok16
theorem first34u32 : FirstRow 1 34 Q34B1U32.sheetRates := firstBound Q34Entry.ok32
theorem first34u64 : FirstRow 2 34 Q34B1U64.sheetRates := firstBound Q34Entry.ok64
theorem first44u16 : FirstRow 0 44 Q44B1U16.sheetRates := firstBound Q44Entry.ok16
theorem first44u32 : FirstRow 1 44 Q44B1U32.sheetRates := firstBound Q44Entry.ok32
theorem first44u64 : FirstRow 2 44 Q44B1U64.sheetRates := firstBound Q44Entry.ok64

structure Remaining : Prop where
  at30u16 : Flight 16 30 Q30B1U16.sheetRates
  at30u32 : Flight 32 30 Q30B1U32.sheetRates
  at34u16 : Flight 16 34 Q34B1U16.sheetRates
  at34u32 : Flight 32 34 Q34B1U32.sheetRates
  at34u64 : Flight 64 34 Q34B1U64.sheetRates
  at44u16 : Flight 16 44 Q44B1U16.sheetRates
  at44u32 : Flight 32 44 Q44B1U32.sheetRates
  at44u64 : Flight 64 44 Q44B1U64.sheetRates

theorem flightRow {k : Fin 3} {q : ℕ} {X : Tape.Rates}
    (p : FirstRow k q X) (h : Flight (Event.width k) q X) :
    ∃ B, CommonSlices (Event.width k) q (if q < 44 then 8 else 10) B ∧ FirstRow k q (B 1) := by
  obtain ⟨B,hb,e⟩ := h
  exact ⟨B,hb,e.symm ▸ p⟩
theorem ready (h : Remaining) : SliceChecks false := by
  intro k q l
  fin_cases k
  · change q ∈ [30, 34, 44] at l
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · exact flightRow first30u16 h.at30u16
    · exact flightRow first34u16 h.at34u16
    · exact flightRow first44u16 h.at44u16
  · change q ∈ [30, 34, 44] at l
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · exact flightRow first30u32 h.at30u32
    · exact flightRow first34u32 h.at34u32
    · exact flightRow first44u32 h.at44u32
  · change q ∈ [34, 44] at l
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · exact flightRow first34u64 h.at34u64
    · exact flightRow first44u64 h.at44u64

theorem paired109 (h : Remaining) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 109 := within109 (ready h)
#print axioms firstBound
#print axioms first30u16
#print axioms first30u32
#print axioms first34u16
#print axioms first34u32
#print axioms first34u64
#print axioms first44u16
#print axioms first44u32
#print axioms first44u64
#print axioms flightRow
#print axioms ready
#print axioms paired109
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
