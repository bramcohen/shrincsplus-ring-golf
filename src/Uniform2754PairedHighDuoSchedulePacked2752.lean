import SheetCheckQ30B10X2752
import SheetCheckQ30B1U16X2752
import SheetCheckQ30B1U32X2752
import SheetCheckQ30B2X2752
import SheetCheckQ30B3X2752
import SheetCheckQ30B4X2752
import SheetCheckQ30B5X2752
import SheetCheckQ30B6X2752
import SheetCheckQ30B7X2752
import SheetCheckQ30B8X2752
import SheetCheckQ30B9X2752
import SheetCheckQ34B10X2752
import SheetCheckQ34B1U16X2752
import SheetCheckQ34B1U32X2752
import SheetCheckQ34B1U64X2752
import SheetCheckQ34B2X2752
import SheetCheckQ34B3X2752
import SheetCheckQ34B4X2752
import SheetCheckQ34B5X2752
import SheetCheckQ34B6X2752
import SheetCheckQ34B7X2752
import SheetCheckQ34B8X2752
import SheetCheckQ34B9X2752
import SheetCheckQ44B10X2752
import SheetCheckQ44B1U16X2752
import SheetCheckQ44B1U32X2752
import SheetCheckQ44B1U64X2752
import SheetCheckQ44B2X2752
import SheetCheckQ44B3X2752
import SheetCheckQ44B4X2752
import SheetCheckQ44B5X2752
import SheetCheckQ44B6X2752
import SheetCheckQ44B7X2752
import SheetCheckQ44B8X2752
import SheetCheckQ44B9X2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps.Duo
open Contacts Paired Paired.RapidRank _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2Kernel.Tile
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 45000
def tableQ30B1U16 : ℕ → Tape.Rates
  | 0 => Tape.step registered 16 0 30 8 (Tape.Duo.cover Q30B1U16.sheetRates)
  | 1 => Tape.Duo.cover Q30B1U16.sheetRates
  | 2 => Tape.Duo.cover Q30B2.sheetRates
  | 3 => Tape.Duo.cover Q30B3.sheetRates
  | 4 => Tape.Duo.cover Q30B4.sheetRates
  | 5 => Tape.Duo.cover Q30B5.sheetRates
  | 6 => Tape.Duo.cover Q30B6.sheetRates
  | 7 => Tape.Duo.cover Q30B7.sheetRates
  | 8 => Tape.Duo.cover Q30B8.sheetRates
  | 9 => Tape.Duo.cover Q30B9.sheetRates
  | 10 => Tape.Duo.cover Q30B10.sheetRates
  | _ => Tape.fastFinish 30
theorem readyQ30B1U16 : Flight 16 30 (Tape.Duo.cover Q30B1U16.sheetRates) := by
  refine ⟨tableQ30B1U16,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 30
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q30B1U16.checkedSheet
  · exact Tape.Duo.prior Q30B2.checkedSheet
  · exact Tape.Duo.full Q30B3.checkedSheet
  · exact Tape.Duo.full Q30B4.checkedSheet
  · exact Tape.Duo.full Q30B5.checkedSheet
  · exact Tape.Duo.full Q30B6.checkedSheet
  · exact Tape.Duo.full Q30B7.checkedSheet
  · exact Tape.Duo.full Q30B8.checkedSheet
  · exact Tape.Duo.full Q30B9.checkedSheet
  · exact Tape.Duo.last Q30B10.checkedSheet
def tableQ30B1U32 : ℕ → Tape.Rates
  | 0 => Tape.step registered 32 0 30 8 (Tape.Duo.cover Q30B1U32.sheetRates)
  | 1 => Tape.Duo.cover Q30B1U32.sheetRates
  | 2 => Tape.Duo.cover Q30B2.sheetRates
  | 3 => Tape.Duo.cover Q30B3.sheetRates
  | 4 => Tape.Duo.cover Q30B4.sheetRates
  | 5 => Tape.Duo.cover Q30B5.sheetRates
  | 6 => Tape.Duo.cover Q30B6.sheetRates
  | 7 => Tape.Duo.cover Q30B7.sheetRates
  | 8 => Tape.Duo.cover Q30B8.sheetRates
  | 9 => Tape.Duo.cover Q30B9.sheetRates
  | 10 => Tape.Duo.cover Q30B10.sheetRates
  | _ => Tape.fastFinish 30
theorem readyQ30B1U32 : Flight 32 30 (Tape.Duo.cover Q30B1U32.sheetRates) := by
  refine ⟨tableQ30B1U32,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 30
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q30B1U32.checkedSheet
  · exact Tape.Duo.prior Q30B2.checkedSheet
  · exact Tape.Duo.full Q30B3.checkedSheet
  · exact Tape.Duo.full Q30B4.checkedSheet
  · exact Tape.Duo.full Q30B5.checkedSheet
  · exact Tape.Duo.full Q30B6.checkedSheet
  · exact Tape.Duo.full Q30B7.checkedSheet
  · exact Tape.Duo.full Q30B8.checkedSheet
  · exact Tape.Duo.full Q30B9.checkedSheet
  · exact Tape.Duo.last Q30B10.checkedSheet
def tableQ34B1U16 : ℕ → Tape.Rates
  | 0 => Tape.step registered 16 0 34 8 (Tape.Duo.cover Q34B1U16.sheetRates)
  | 1 => Tape.Duo.cover Q34B1U16.sheetRates
  | 2 => Tape.Duo.cover Q34B2.sheetRates
  | 3 => Tape.Duo.cover Q34B3.sheetRates
  | 4 => Tape.Duo.cover Q34B4.sheetRates
  | 5 => Tape.Duo.cover Q34B5.sheetRates
  | 6 => Tape.Duo.cover Q34B6.sheetRates
  | 7 => Tape.Duo.cover Q34B7.sheetRates
  | 8 => Tape.Duo.cover Q34B8.sheetRates
  | 9 => Tape.Duo.cover Q34B9.sheetRates
  | 10 => Tape.Duo.cover Q34B10.sheetRates
  | _ => Tape.fastFinish 34
theorem readyQ34B1U16 : Flight 16 34 (Tape.Duo.cover Q34B1U16.sheetRates) := by
  refine ⟨tableQ34B1U16,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 34
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q34B1U16.checkedSheet
  · exact Tape.Duo.full Q34B2.checkedSheet
  · exact Tape.Duo.full Q34B3.checkedSheet
  · exact Tape.Duo.full Q34B4.checkedSheet
  · exact Tape.Duo.full Q34B5.checkedSheet
  · exact Tape.Duo.full Q34B6.checkedSheet
  · exact Tape.Duo.full Q34B7.checkedSheet
  · exact Tape.Duo.full Q34B8.checkedSheet
  · exact Tape.Duo.full Q34B9.checkedSheet
  · exact Tape.Duo.last Q34B10.checkedSheet
def tableQ34B1U32 : ℕ → Tape.Rates
  | 0 => Tape.step registered 32 0 34 8 (Tape.Duo.cover Q34B1U32.sheetRates)
  | 1 => Tape.Duo.cover Q34B1U32.sheetRates
  | 2 => Tape.Duo.cover Q34B2.sheetRates
  | 3 => Tape.Duo.cover Q34B3.sheetRates
  | 4 => Tape.Duo.cover Q34B4.sheetRates
  | 5 => Tape.Duo.cover Q34B5.sheetRates
  | 6 => Tape.Duo.cover Q34B6.sheetRates
  | 7 => Tape.Duo.cover Q34B7.sheetRates
  | 8 => Tape.Duo.cover Q34B8.sheetRates
  | 9 => Tape.Duo.cover Q34B9.sheetRates
  | 10 => Tape.Duo.cover Q34B10.sheetRates
  | _ => Tape.fastFinish 34
theorem readyQ34B1U32 : Flight 32 34 (Tape.Duo.cover Q34B1U32.sheetRates) := by
  refine ⟨tableQ34B1U32,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 34
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q34B1U32.checkedSheet
  · exact Tape.Duo.full Q34B2.checkedSheet
  · exact Tape.Duo.full Q34B3.checkedSheet
  · exact Tape.Duo.full Q34B4.checkedSheet
  · exact Tape.Duo.full Q34B5.checkedSheet
  · exact Tape.Duo.full Q34B6.checkedSheet
  · exact Tape.Duo.full Q34B7.checkedSheet
  · exact Tape.Duo.full Q34B8.checkedSheet
  · exact Tape.Duo.full Q34B9.checkedSheet
  · exact Tape.Duo.last Q34B10.checkedSheet
def tableQ34B1U64 : ℕ → Tape.Rates
  | 0 => Tape.step registered 64 0 34 8 (Tape.Duo.cover Q34B1U64.sheetRates)
  | 1 => Tape.Duo.cover Q34B1U64.sheetRates
  | 2 => Tape.Duo.cover Q34B2.sheetRates
  | 3 => Tape.Duo.cover Q34B3.sheetRates
  | 4 => Tape.Duo.cover Q34B4.sheetRates
  | 5 => Tape.Duo.cover Q34B5.sheetRates
  | 6 => Tape.Duo.cover Q34B6.sheetRates
  | 7 => Tape.Duo.cover Q34B7.sheetRates
  | 8 => Tape.Duo.cover Q34B8.sheetRates
  | 9 => Tape.Duo.cover Q34B9.sheetRates
  | 10 => Tape.Duo.cover Q34B10.sheetRates
  | _ => Tape.fastFinish 34
theorem readyQ34B1U64 : Flight 64 34 (Tape.Duo.cover Q34B1U64.sheetRates) := by
  refine ⟨tableQ34B1U64,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 34
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.prior Q34B1U64.checkedSheet
  · exact Tape.Duo.full Q34B2.checkedSheet
  · exact Tape.Duo.full Q34B3.checkedSheet
  · exact Tape.Duo.full Q34B4.checkedSheet
  · exact Tape.Duo.full Q34B5.checkedSheet
  · exact Tape.Duo.full Q34B6.checkedSheet
  · exact Tape.Duo.full Q34B7.checkedSheet
  · exact Tape.Duo.full Q34B8.checkedSheet
  · exact Tape.Duo.full Q34B9.checkedSheet
  · exact Tape.Duo.last Q34B10.checkedSheet
def tableQ44B1U16 : ℕ → Tape.Rates
  | 0 => Tape.step registered 16 0 44 10 (Tape.Duo.cover Q44B1U16.sheetRates)
  | 1 => Tape.Duo.cover Q44B1U16.sheetRates
  | 2 => Tape.Duo.cover Q44B2.sheetRates
  | 3 => Tape.Duo.cover Q44B3.sheetRates
  | 4 => Tape.Duo.cover Q44B4.sheetRates
  | 5 => Tape.Duo.cover Q44B5.sheetRates
  | 6 => Tape.Duo.cover Q44B6.sheetRates
  | 7 => Tape.Duo.cover Q44B7.sheetRates
  | 8 => Tape.Duo.cover Q44B8.sheetRates
  | 9 => Tape.Duo.cover Q44B9.sheetRates
  | 10 => Tape.Duo.cover Q44B10.sheetRates
  | _ => Tape.fastFinish 44
theorem readyQ44B1U16 : Flight 16 44 (Tape.Duo.cover Q44B1U16.sheetRates) := by
  refine ⟨tableQ44B1U16,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 44
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q44B1U16.checkedSheet
  · exact Tape.Duo.full Q44B2.checkedSheet
  · exact Tape.Duo.full Q44B3.checkedSheet
  · exact Tape.Duo.full Q44B4.checkedSheet
  · exact Tape.Duo.full Q44B5.checkedSheet
  · exact Tape.Duo.full Q44B6.checkedSheet
  · exact Tape.Duo.full Q44B7.checkedSheet
  · exact Tape.Duo.full Q44B8.checkedSheet
  · exact Tape.Duo.prior Q44B9.checkedSheet
  · exact Tape.Duo.last Q44B10.checkedSheet
def tableQ44B1U32 : ℕ → Tape.Rates
  | 0 => Tape.step registered 32 0 44 10 (Tape.Duo.cover Q44B1U32.sheetRates)
  | 1 => Tape.Duo.cover Q44B1U32.sheetRates
  | 2 => Tape.Duo.cover Q44B2.sheetRates
  | 3 => Tape.Duo.cover Q44B3.sheetRates
  | 4 => Tape.Duo.cover Q44B4.sheetRates
  | 5 => Tape.Duo.cover Q44B5.sheetRates
  | 6 => Tape.Duo.cover Q44B6.sheetRates
  | 7 => Tape.Duo.cover Q44B7.sheetRates
  | 8 => Tape.Duo.cover Q44B8.sheetRates
  | 9 => Tape.Duo.cover Q44B9.sheetRates
  | 10 => Tape.Duo.cover Q44B10.sheetRates
  | _ => Tape.fastFinish 44
theorem readyQ44B1U32 : Flight 32 44 (Tape.Duo.cover Q44B1U32.sheetRates) := by
  refine ⟨tableQ44B1U32,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 44
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q44B1U32.checkedSheet
  · exact Tape.Duo.full Q44B2.checkedSheet
  · exact Tape.Duo.full Q44B3.checkedSheet
  · exact Tape.Duo.full Q44B4.checkedSheet
  · exact Tape.Duo.full Q44B5.checkedSheet
  · exact Tape.Duo.full Q44B6.checkedSheet
  · exact Tape.Duo.full Q44B7.checkedSheet
  · exact Tape.Duo.full Q44B8.checkedSheet
  · exact Tape.Duo.prior Q44B9.checkedSheet
  · exact Tape.Duo.last Q44B10.checkedSheet
def tableQ44B1U64 : ℕ → Tape.Rates
  | 0 => Tape.step registered 64 0 44 10 (Tape.Duo.cover Q44B1U64.sheetRates)
  | 1 => Tape.Duo.cover Q44B1U64.sheetRates
  | 2 => Tape.Duo.cover Q44B2.sheetRates
  | 3 => Tape.Duo.cover Q44B3.sheetRates
  | 4 => Tape.Duo.cover Q44B4.sheetRates
  | 5 => Tape.Duo.cover Q44B5.sheetRates
  | 6 => Tape.Duo.cover Q44B6.sheetRates
  | 7 => Tape.Duo.cover Q44B7.sheetRates
  | 8 => Tape.Duo.cover Q44B8.sheetRates
  | 9 => Tape.Duo.cover Q44B9.sheetRates
  | 10 => Tape.Duo.cover Q44B10.sheetRates
  | _ => Tape.fastFinish 44
theorem readyQ44B1U64 : Flight 64 44 (Tape.Duo.cover Q44B1U64.sheetRates) := by
  refine ⟨tableQ44B1U64,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 44
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.prior Q44B1U64.checkedSheet
  · exact Tape.Duo.full Q44B2.checkedSheet
  · exact Tape.Duo.full Q44B3.checkedSheet
  · exact Tape.Duo.full Q44B4.checkedSheet
  · exact Tape.Duo.full Q44B5.checkedSheet
  · exact Tape.Duo.full Q44B6.checkedSheet
  · exact Tape.Duo.full Q44B7.checkedSheet
  · exact Tape.Duo.full Q44B8.checkedSheet
  · exact Tape.Duo.prior Q44B9.checkedSheet
  · exact Tape.Duo.last Q44B10.checkedSheet
theorem joined : SliceChecks false := by
  intro k q l
  fin_cases k
  · change q ∈ [30, 34, 44] at l
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · exact flightRow (entryDuo first30u16) (readyQ30B1U16)
    · exact flightRow (entryDuo first34u16) (readyQ34B1U16)
    · exact flightRow (entryDuo first44u16) (readyQ44B1U16)
  · change q ∈ [30, 34, 44] at l
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · exact flightRow (entryDuo first30u32) (readyQ30B1U32)
    · exact flightRow (entryDuo first34u32) (readyQ34B1U32)
    · exact flightRow (entryDuo first44u32) (readyQ44B1U32)
  · change q ∈ [34, 44] at l
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · exact flightRow (entryDuo first34u64) (readyQ34B1U64)
    · exact flightRow (entryDuo first44u64) (readyQ44B1U64)
theorem scheduled109 :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 109 :=
  within109 (joined)
#print axioms readyQ30B1U16
#print axioms readyQ30B1U32
#print axioms readyQ34B1U16
#print axioms readyQ34B1U32
#print axioms readyQ34B1U64
#print axioms readyQ44B1U16
#print axioms readyQ44B1U32
#print axioms readyQ44B1U64
#print axioms joined
#print axioms scheduled109
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps.Duo
