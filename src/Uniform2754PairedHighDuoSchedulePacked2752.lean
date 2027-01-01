import Uniform2754PairedHighDuoSoundPacked2752
import Uniform2754PairedHighQ30B10JoinedPacked2752
import Uniform2754PairedHighBundleQ44B2Q44B1U16Q44B1U32Q30B9Packed2752
import Uniform2754PairedHighBundleQ30B8Q30B7Q30B6Q30B5Packed2752
import Uniform2754PairedHighBundleQ30B4Q30B3Q30B1U16Q30B1U32Packed2752
import Uniform2754PairedHighQ30B2JoinedPacked2752
import Uniform2754PairedHighQ34B10JoinedPacked2752
import Uniform2754PairedHighBundleQ34B9Q34B8Q34B7Q34B6Packed2752
import Uniform2754PairedHighBundleQ34B5Q34B4Q34B3Q34B2Packed2752
import Uniform2754PairedHighBundleQ34B1U16Q34B1U32Q44B8Q44B7Packed2752
import Uniform2754PairedHighQ34B1U64JoinedPacked2752
import Uniform2754PairedHighQ44B10JoinedPacked2752
import Uniform2754PairedHighQ44B9JoinedPacked2752
import Uniform2754PairedHighBundleQ44B6Q44B5Q44B4Q44B3Packed2752
import Uniform2754PairedHighQ44B1U64JoinedPacked2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps.Duo
open Contacts Paired Paired.RapidRank _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2Kernel.Tile
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 45000
def tableQ30B1U16 : ℕ → Tape.Rates
  | 0 => Tape.step registered 16 0 30 8 (Tape.Duo.cover Q30B1U16.output)
  | 1 => Tape.Duo.cover Q30B1U16.output
  | 2 => Tape.Duo.cover Q30B2.output
  | 3 => Tape.Duo.cover Q30B3.output
  | 4 => Tape.Duo.cover Q30B4.output
  | 5 => Tape.Duo.cover Q30B5.output
  | 6 => Tape.Duo.cover Q30B6.output
  | 7 => Tape.Duo.cover Q30B7.output
  | 8 => Tape.Duo.cover Q30B8.output
  | 9 => Tape.Duo.cover Q30B9.output
  | 10 => Tape.Duo.cover Q30B10.output
  | _ => Tape.fastFinish 30
theorem readyQ30B1U16 : Flight 16 30 (Tape.Duo.cover Q30B1U16.output) := by
  refine ⟨tableQ30B1U16,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 30
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q30B1U16.complete
  · exact Tape.Duo.prior Q30B2.complete
  · exact Tape.Duo.full Q30B3.complete
  · exact Tape.Duo.full Q30B4.complete
  · exact Tape.Duo.full Q30B5.complete
  · exact Tape.Duo.full Q30B6.complete
  · exact Tape.Duo.full Q30B7.complete
  · exact Tape.Duo.full Q30B8.complete
  · exact Tape.Duo.full Q30B9.complete
  · exact Tape.Duo.last Q30B10.complete
def tableQ30B1U32 : ℕ → Tape.Rates
  | 0 => Tape.step registered 32 0 30 8 (Tape.Duo.cover Q30B1U32.output)
  | 1 => Tape.Duo.cover Q30B1U32.output
  | 2 => Tape.Duo.cover Q30B2.output
  | 3 => Tape.Duo.cover Q30B3.output
  | 4 => Tape.Duo.cover Q30B4.output
  | 5 => Tape.Duo.cover Q30B5.output
  | 6 => Tape.Duo.cover Q30B6.output
  | 7 => Tape.Duo.cover Q30B7.output
  | 8 => Tape.Duo.cover Q30B8.output
  | 9 => Tape.Duo.cover Q30B9.output
  | 10 => Tape.Duo.cover Q30B10.output
  | _ => Tape.fastFinish 30
theorem readyQ30B1U32 : Flight 32 30 (Tape.Duo.cover Q30B1U32.output) := by
  refine ⟨tableQ30B1U32,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 30
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q30B1U32.complete
  · exact Tape.Duo.prior Q30B2.complete
  · exact Tape.Duo.full Q30B3.complete
  · exact Tape.Duo.full Q30B4.complete
  · exact Tape.Duo.full Q30B5.complete
  · exact Tape.Duo.full Q30B6.complete
  · exact Tape.Duo.full Q30B7.complete
  · exact Tape.Duo.full Q30B8.complete
  · exact Tape.Duo.full Q30B9.complete
  · exact Tape.Duo.last Q30B10.complete
def tableQ34B1U16 : ℕ → Tape.Rates
  | 0 => Tape.step registered 16 0 34 8 (Tape.Duo.cover Q34B1U16.output)
  | 1 => Tape.Duo.cover Q34B1U16.output
  | 2 => Tape.Duo.cover Q34B2.output
  | 3 => Tape.Duo.cover Q34B3.output
  | 4 => Tape.Duo.cover Q34B4.output
  | 5 => Tape.Duo.cover Q34B5.output
  | 6 => Tape.Duo.cover Q34B6.output
  | 7 => Tape.Duo.cover Q34B7.output
  | 8 => Tape.Duo.cover Q34B8.output
  | 9 => Tape.Duo.cover Q34B9.output
  | 10 => Tape.Duo.cover Q34B10.output
  | _ => Tape.fastFinish 34
theorem readyQ34B1U16 : Flight 16 34 (Tape.Duo.cover Q34B1U16.output) := by
  refine ⟨tableQ34B1U16,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 34
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q34B1U16.complete
  · exact Tape.Duo.full Q34B2.complete
  · exact Tape.Duo.full Q34B3.complete
  · exact Tape.Duo.full Q34B4.complete
  · exact Tape.Duo.full Q34B5.complete
  · exact Tape.Duo.full Q34B6.complete
  · exact Tape.Duo.full Q34B7.complete
  · exact Tape.Duo.full Q34B8.complete
  · exact Tape.Duo.full Q34B9.complete
  · exact Tape.Duo.last Q34B10.complete
def tableQ34B1U32 : ℕ → Tape.Rates
  | 0 => Tape.step registered 32 0 34 8 (Tape.Duo.cover Q34B1U32.output)
  | 1 => Tape.Duo.cover Q34B1U32.output
  | 2 => Tape.Duo.cover Q34B2.output
  | 3 => Tape.Duo.cover Q34B3.output
  | 4 => Tape.Duo.cover Q34B4.output
  | 5 => Tape.Duo.cover Q34B5.output
  | 6 => Tape.Duo.cover Q34B6.output
  | 7 => Tape.Duo.cover Q34B7.output
  | 8 => Tape.Duo.cover Q34B8.output
  | 9 => Tape.Duo.cover Q34B9.output
  | 10 => Tape.Duo.cover Q34B10.output
  | _ => Tape.fastFinish 34
theorem readyQ34B1U32 : Flight 32 34 (Tape.Duo.cover Q34B1U32.output) := by
  refine ⟨tableQ34B1U32,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 34
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q34B1U32.complete
  · exact Tape.Duo.full Q34B2.complete
  · exact Tape.Duo.full Q34B3.complete
  · exact Tape.Duo.full Q34B4.complete
  · exact Tape.Duo.full Q34B5.complete
  · exact Tape.Duo.full Q34B6.complete
  · exact Tape.Duo.full Q34B7.complete
  · exact Tape.Duo.full Q34B8.complete
  · exact Tape.Duo.full Q34B9.complete
  · exact Tape.Duo.last Q34B10.complete
def tableQ34B1U64 : ℕ → Tape.Rates
  | 0 => Tape.step registered 64 0 34 8 (Tape.Duo.cover Q34B1U64.output)
  | 1 => Tape.Duo.cover Q34B1U64.output
  | 2 => Tape.Duo.cover Q34B2.output
  | 3 => Tape.Duo.cover Q34B3.output
  | 4 => Tape.Duo.cover Q34B4.output
  | 5 => Tape.Duo.cover Q34B5.output
  | 6 => Tape.Duo.cover Q34B6.output
  | 7 => Tape.Duo.cover Q34B7.output
  | 8 => Tape.Duo.cover Q34B8.output
  | 9 => Tape.Duo.cover Q34B9.output
  | 10 => Tape.Duo.cover Q34B10.output
  | _ => Tape.fastFinish 34
theorem readyQ34B1U64 : Flight 64 34 (Tape.Duo.cover Q34B1U64.output) := by
  refine ⟨tableQ34B1U64,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 34
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.prior Q34B1U64.complete
  · exact Tape.Duo.full Q34B2.complete
  · exact Tape.Duo.full Q34B3.complete
  · exact Tape.Duo.full Q34B4.complete
  · exact Tape.Duo.full Q34B5.complete
  · exact Tape.Duo.full Q34B6.complete
  · exact Tape.Duo.full Q34B7.complete
  · exact Tape.Duo.full Q34B8.complete
  · exact Tape.Duo.full Q34B9.complete
  · exact Tape.Duo.last Q34B10.complete
def tableQ44B1U16 : ℕ → Tape.Rates
  | 0 => Tape.step registered 16 0 44 10 (Tape.Duo.cover Q44B1U16.output)
  | 1 => Tape.Duo.cover Q44B1U16.output
  | 2 => Tape.Duo.cover Q44B2.output
  | 3 => Tape.Duo.cover Q44B3.output
  | 4 => Tape.Duo.cover Q44B4.output
  | 5 => Tape.Duo.cover Q44B5.output
  | 6 => Tape.Duo.cover Q44B6.output
  | 7 => Tape.Duo.cover Q44B7.output
  | 8 => Tape.Duo.cover Q44B8.output
  | 9 => Tape.Duo.cover Q44B9.output
  | 10 => Tape.Duo.cover Q44B10.output
  | _ => Tape.fastFinish 44
theorem readyQ44B1U16 : Flight 16 44 (Tape.Duo.cover Q44B1U16.output) := by
  refine ⟨tableQ44B1U16,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 44
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q44B1U16.complete
  · exact Tape.Duo.full Q44B2.complete
  · exact Tape.Duo.full Q44B3.complete
  · exact Tape.Duo.full Q44B4.complete
  · exact Tape.Duo.full Q44B5.complete
  · exact Tape.Duo.full Q44B6.complete
  · exact Tape.Duo.full Q44B7.complete
  · exact Tape.Duo.full Q44B8.complete
  · exact Tape.Duo.prior Q44B9.complete
  · exact Tape.Duo.last Q44B10.complete
def tableQ44B1U32 : ℕ → Tape.Rates
  | 0 => Tape.step registered 32 0 44 10 (Tape.Duo.cover Q44B1U32.output)
  | 1 => Tape.Duo.cover Q44B1U32.output
  | 2 => Tape.Duo.cover Q44B2.output
  | 3 => Tape.Duo.cover Q44B3.output
  | 4 => Tape.Duo.cover Q44B4.output
  | 5 => Tape.Duo.cover Q44B5.output
  | 6 => Tape.Duo.cover Q44B6.output
  | 7 => Tape.Duo.cover Q44B7.output
  | 8 => Tape.Duo.cover Q44B8.output
  | 9 => Tape.Duo.cover Q44B9.output
  | 10 => Tape.Duo.cover Q44B10.output
  | _ => Tape.fastFinish 44
theorem readyQ44B1U32 : Flight 32 44 (Tape.Duo.cover Q44B1U32.output) := by
  refine ⟨tableQ44B1U32,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 44
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.full Q44B1U32.complete
  · exact Tape.Duo.full Q44B2.complete
  · exact Tape.Duo.full Q44B3.complete
  · exact Tape.Duo.full Q44B4.complete
  · exact Tape.Duo.full Q44B5.complete
  · exact Tape.Duo.full Q44B6.complete
  · exact Tape.Duo.full Q44B7.complete
  · exact Tape.Duo.full Q44B8.complete
  · exact Tape.Duo.prior Q44B9.complete
  · exact Tape.Duo.last Q44B10.complete
def tableQ44B1U64 : ℕ → Tape.Rates
  | 0 => Tape.step registered 64 0 44 10 (Tape.Duo.cover Q44B1U64.output)
  | 1 => Tape.Duo.cover Q44B1U64.output
  | 2 => Tape.Duo.cover Q44B2.output
  | 3 => Tape.Duo.cover Q44B3.output
  | 4 => Tape.Duo.cover Q44B4.output
  | 5 => Tape.Duo.cover Q44B5.output
  | 6 => Tape.Duo.cover Q44B6.output
  | 7 => Tape.Duo.cover Q44B7.output
  | 8 => Tape.Duo.cover Q44B8.output
  | 9 => Tape.Duo.cover Q44B9.output
  | 10 => Tape.Duo.cover Q44B10.output
  | _ => Tape.fastFinish 44
theorem readyQ44B1U64 : Flight 64 44 (Tape.Duo.cover Q44B1U64.output) := by
  refine ⟨tableQ44B1U64,byStages ?_ ?_ ?_,rfl⟩
  · exact Tape.fastFinishEq 44
  · exact rfl
  intro b hb bl
  interval_cases b
  · exact Tape.Duo.prior Q44B1U64.complete
  · exact Tape.Duo.full Q44B2.complete
  · exact Tape.Duo.full Q44B3.complete
  · exact Tape.Duo.full Q44B4.complete
  · exact Tape.Duo.full Q44B5.complete
  · exact Tape.Duo.full Q44B6.complete
  · exact Tape.Duo.full Q44B7.complete
  · exact Tape.Duo.full Q44B8.complete
  · exact Tape.Duo.prior Q44B9.complete
  · exact Tape.Duo.last Q44B10.complete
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
