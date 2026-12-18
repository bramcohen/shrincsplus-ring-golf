import Uniform2754PairedHighMediumBoundary
import Uniform2754PairedHighJoin
import Uniform2754PairedHighMediumStep10
import Uniform2754PairedHighMediumStep9
import Uniform2754PairedHighMediumStep8
import Uniform2754PairedHighMediumStep7
import Uniform2754PairedHighMediumStep6
import Uniform2754PairedHighMediumStep5
import Uniform2754PairedHighMediumStep4
import Uniform2754PairedHighMediumStep3
import Uniform2754PairedHighMediumStep2
import Uniform2754PairedHighMediumStepU16
import Uniform2754PairedHighMediumStepU32
import Uniform2754PairedHighMediumStepU64

namespace Alias29.PairLite.Tape.P2M
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
theorem step11base : P2Kernel.M.w11 = wideRoll registered 16 50 0 := terminalExact registered
theorem lightEq (u b q : ℕ) (B : Rates) :
    P2Kernel.fastBroad u b q B = broad registered u b q B := P2.fastBroadEq u b q B
theorem hit10 : hits P2Kernel.M.stage10 P2Kernel.M.z10 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stage10) (z:=P2Kernel.M.z10) (lo:=0) (n:=8)
      P2Kernel.M.s10k0f0 P2Kernel.M.s10k0f1 P2Kernel.M.s10k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stage10) (z:=P2Kernel.M.z10) (lo:=8) (n:=8)
      P2Kernel.M.s10k8f0 P2Kernel.M.s10k8f1 P2Kernel.M.s10k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stage10) (z:=P2Kernel.M.z10) (lo:=16) (n:=11)
      P2Kernel.M.s10k16f0 P2Kernel.M.s10k16f1 P2Kernel.M.s10k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stage10) (z:=P2Kernel.M.z10) (lo:=27) (n:=12)
      P2Kernel.M.s10k27f0 P2Kernel.M.s10k27f1 P2Kernel.M.s10k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stage10) (z:=P2Kernel.M.z10) (lo:=39) (n:=12)
      P2Kernel.M.s10k39f0 P2Kernel.M.s10k39f1 P2Kernel.M.s10k39f2 k f (by omega) (by omega) hf
theorem step10 : P2Kernel.M.w10 = wideRoll registered 16 50 1 := by
  change P2Kernel.M.cache P2Kernel.M.stage10 P2Kernel.M.z10 = _
  rw [exactCache hit10, P2Kernel.M.stage10, P2Kernel.sharedBroadEq, lightEq, step11base]
  rfl
theorem hit9 : hits P2Kernel.M.stage9 P2Kernel.M.z9 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stage9) (z:=P2Kernel.M.z9) (lo:=0) (n:=8)
      P2Kernel.M.s9k0f0 P2Kernel.M.s9k0f1 P2Kernel.M.s9k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stage9) (z:=P2Kernel.M.z9) (lo:=8) (n:=8)
      P2Kernel.M.s9k8f0 P2Kernel.M.s9k8f1 P2Kernel.M.s9k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stage9) (z:=P2Kernel.M.z9) (lo:=16) (n:=11)
      P2Kernel.M.s9k16f0 P2Kernel.M.s9k16f1 P2Kernel.M.s9k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stage9) (z:=P2Kernel.M.z9) (lo:=27) (n:=12)
      P2Kernel.M.s9k27f0 P2Kernel.M.s9k27f1 P2Kernel.M.s9k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stage9) (z:=P2Kernel.M.z9) (lo:=39) (n:=12)
      P2Kernel.M.s9k39f0 P2Kernel.M.s9k39f1 P2Kernel.M.s9k39f2 k f (by omega) (by omega) hf
theorem step9 : P2Kernel.M.w9 = wideRoll registered 16 50 2 := by
  change P2Kernel.M.cache P2Kernel.M.stage9 P2Kernel.M.z9 = _
  rw [exactCache hit9, P2Kernel.M.stage9, P2Kernel.sharedBroadEq, lightEq, step10]
  rfl
theorem hit8 : hits P2Kernel.M.stage8 P2Kernel.M.z8 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stage8) (z:=P2Kernel.M.z8) (lo:=0) (n:=8)
      P2Kernel.M.s8k0f0 P2Kernel.M.s8k0f1 P2Kernel.M.s8k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stage8) (z:=P2Kernel.M.z8) (lo:=8) (n:=8)
      P2Kernel.M.s8k8f0 P2Kernel.M.s8k8f1 P2Kernel.M.s8k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stage8) (z:=P2Kernel.M.z8) (lo:=16) (n:=11)
      P2Kernel.M.s8k16f0 P2Kernel.M.s8k16f1 P2Kernel.M.s8k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stage8) (z:=P2Kernel.M.z8) (lo:=27) (n:=12)
      P2Kernel.M.s8k27f0 P2Kernel.M.s8k27f1 P2Kernel.M.s8k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stage8) (z:=P2Kernel.M.z8) (lo:=39) (n:=12)
      P2Kernel.M.s8k39f0 P2Kernel.M.s8k39f1 P2Kernel.M.s8k39f2 k f (by omega) (by omega) hf
theorem step8 : P2Kernel.M.w8 = wideRoll registered 16 50 3 := by
  change P2Kernel.M.cache P2Kernel.M.stage8 P2Kernel.M.z8 = _
  rw [exactCache hit8, P2Kernel.M.stage8, P2Kernel.sharedBroadEq, lightEq, step9]
  rfl
theorem hit7 : hits P2Kernel.M.stage7 P2Kernel.M.z7 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stage7) (z:=P2Kernel.M.z7) (lo:=0) (n:=8)
      P2Kernel.M.s7k0f0 P2Kernel.M.s7k0f1 P2Kernel.M.s7k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stage7) (z:=P2Kernel.M.z7) (lo:=8) (n:=8)
      P2Kernel.M.s7k8f0 P2Kernel.M.s7k8f1 P2Kernel.M.s7k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stage7) (z:=P2Kernel.M.z7) (lo:=16) (n:=11)
      P2Kernel.M.s7k16f0 P2Kernel.M.s7k16f1 P2Kernel.M.s7k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stage7) (z:=P2Kernel.M.z7) (lo:=27) (n:=12)
      P2Kernel.M.s7k27f0 P2Kernel.M.s7k27f1 P2Kernel.M.s7k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stage7) (z:=P2Kernel.M.z7) (lo:=39) (n:=12)
      P2Kernel.M.s7k39f0 P2Kernel.M.s7k39f1 P2Kernel.M.s7k39f2 k f (by omega) (by omega) hf
theorem step7 : P2Kernel.M.w7 = wideRoll registered 16 50 4 := by
  change P2Kernel.M.cache P2Kernel.M.stage7 P2Kernel.M.z7 = _
  rw [exactCache hit7, P2Kernel.M.stage7, P2Kernel.sharedBroadEq, lightEq, step8]
  rfl
theorem hit6 : hits P2Kernel.M.stage6 P2Kernel.M.z6 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stage6) (z:=P2Kernel.M.z6) (lo:=0) (n:=8)
      P2Kernel.M.s6k0f0 P2Kernel.M.s6k0f1 P2Kernel.M.s6k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stage6) (z:=P2Kernel.M.z6) (lo:=8) (n:=8)
      P2Kernel.M.s6k8f0 P2Kernel.M.s6k8f1 P2Kernel.M.s6k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stage6) (z:=P2Kernel.M.z6) (lo:=16) (n:=11)
      P2Kernel.M.s6k16f0 P2Kernel.M.s6k16f1 P2Kernel.M.s6k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stage6) (z:=P2Kernel.M.z6) (lo:=27) (n:=12)
      P2Kernel.M.s6k27f0 P2Kernel.M.s6k27f1 P2Kernel.M.s6k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stage6) (z:=P2Kernel.M.z6) (lo:=39) (n:=12)
      P2Kernel.M.s6k39f0 P2Kernel.M.s6k39f1 P2Kernel.M.s6k39f2 k f (by omega) (by omega) hf
theorem step6 : P2Kernel.M.w6 = wideRoll registered 16 50 5 := by
  change P2Kernel.M.cache P2Kernel.M.stage6 P2Kernel.M.z6 = _
  rw [exactCache hit6, P2Kernel.M.stage6, P2Kernel.sharedBroadEq, lightEq, step7]
  rfl
theorem hit5 : hits P2Kernel.M.stage5 P2Kernel.M.z5 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stage5) (z:=P2Kernel.M.z5) (lo:=0) (n:=8)
      P2Kernel.M.s5k0f0 P2Kernel.M.s5k0f1 P2Kernel.M.s5k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stage5) (z:=P2Kernel.M.z5) (lo:=8) (n:=8)
      P2Kernel.M.s5k8f0 P2Kernel.M.s5k8f1 P2Kernel.M.s5k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stage5) (z:=P2Kernel.M.z5) (lo:=16) (n:=11)
      P2Kernel.M.s5k16f0 P2Kernel.M.s5k16f1 P2Kernel.M.s5k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stage5) (z:=P2Kernel.M.z5) (lo:=27) (n:=12)
      P2Kernel.M.s5k27f0 P2Kernel.M.s5k27f1 P2Kernel.M.s5k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stage5) (z:=P2Kernel.M.z5) (lo:=39) (n:=12)
      P2Kernel.M.s5k39f0 P2Kernel.M.s5k39f1 P2Kernel.M.s5k39f2 k f (by omega) (by omega) hf
theorem step5 : P2Kernel.M.w5 = wideRoll registered 16 50 6 := by
  change P2Kernel.M.cache P2Kernel.M.stage5 P2Kernel.M.z5 = _
  rw [exactCache hit5, P2Kernel.M.stage5, P2Kernel.sharedBroadEq, lightEq, step6]
  rfl
theorem hit4 : hits P2Kernel.M.stage4 P2Kernel.M.z4 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stage4) (z:=P2Kernel.M.z4) (lo:=0) (n:=8)
      P2Kernel.M.s4k0f0 P2Kernel.M.s4k0f1 P2Kernel.M.s4k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stage4) (z:=P2Kernel.M.z4) (lo:=8) (n:=8)
      P2Kernel.M.s4k8f0 P2Kernel.M.s4k8f1 P2Kernel.M.s4k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stage4) (z:=P2Kernel.M.z4) (lo:=16) (n:=11)
      P2Kernel.M.s4k16f0 P2Kernel.M.s4k16f1 P2Kernel.M.s4k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stage4) (z:=P2Kernel.M.z4) (lo:=27) (n:=12)
      P2Kernel.M.s4k27f0 P2Kernel.M.s4k27f1 P2Kernel.M.s4k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stage4) (z:=P2Kernel.M.z4) (lo:=39) (n:=12)
      P2Kernel.M.s4k39f0 P2Kernel.M.s4k39f1 P2Kernel.M.s4k39f2 k f (by omega) (by omega) hf
theorem step4 : P2Kernel.M.w4 = wideRoll registered 16 50 7 := by
  change P2Kernel.M.cache P2Kernel.M.stage4 P2Kernel.M.z4 = _
  rw [exactCache hit4, P2Kernel.M.stage4, P2Kernel.sharedBroadEq, lightEq, step5]
  rfl
theorem hit3 : hits P2Kernel.M.stage3 P2Kernel.M.z3 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stage3) (z:=P2Kernel.M.z3) (lo:=0) (n:=8)
      P2Kernel.M.s3k0f0 P2Kernel.M.s3k0f1 P2Kernel.M.s3k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stage3) (z:=P2Kernel.M.z3) (lo:=8) (n:=8)
      P2Kernel.M.s3k8f0 P2Kernel.M.s3k8f1 P2Kernel.M.s3k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stage3) (z:=P2Kernel.M.z3) (lo:=16) (n:=11)
      P2Kernel.M.s3k16f0 P2Kernel.M.s3k16f1 P2Kernel.M.s3k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stage3) (z:=P2Kernel.M.z3) (lo:=27) (n:=12)
      P2Kernel.M.s3k27f0 P2Kernel.M.s3k27f1 P2Kernel.M.s3k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stage3) (z:=P2Kernel.M.z3) (lo:=39) (n:=12)
      P2Kernel.M.s3k39f0 P2Kernel.M.s3k39f1 P2Kernel.M.s3k39f2 k f (by omega) (by omega) hf
theorem step3 : P2Kernel.M.w3 = wideRoll registered 16 50 8 := by
  change P2Kernel.M.cache P2Kernel.M.stage3 P2Kernel.M.z3 = _
  rw [exactCache hit3, P2Kernel.M.stage3, P2Kernel.sharedBroadEq, lightEq, step4]
  rfl
theorem hit2 : hits P2Kernel.M.stage2 P2Kernel.M.z2 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stage2) (z:=P2Kernel.M.z2) (lo:=0) (n:=8)
      P2Kernel.M.s2k0f0 P2Kernel.M.s2k0f1 P2Kernel.M.s2k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stage2) (z:=P2Kernel.M.z2) (lo:=8) (n:=8)
      P2Kernel.M.s2k8f0 P2Kernel.M.s2k8f1 P2Kernel.M.s2k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stage2) (z:=P2Kernel.M.z2) (lo:=16) (n:=11)
      P2Kernel.M.s2k16f0 P2Kernel.M.s2k16f1 P2Kernel.M.s2k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stage2) (z:=P2Kernel.M.z2) (lo:=27) (n:=12)
      P2Kernel.M.s2k27f0 P2Kernel.M.s2k27f1 P2Kernel.M.s2k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stage2) (z:=P2Kernel.M.z2) (lo:=39) (n:=12)
      P2Kernel.M.s2k39f0 P2Kernel.M.s2k39f1 P2Kernel.M.s2k39f2 k f (by omega) (by omega) hf
theorem step2 : P2Kernel.M.w2 = wideRoll registered 16 50 9 := by
  change P2Kernel.M.cache P2Kernel.M.stage2 P2Kernel.M.z2 = _
  rw [exactCache hit2, P2Kernel.M.stage2, P2Kernel.sharedBroadEq, lightEq, step3]
  rfl
theorem hitU16 : hits P2Kernel.M.stageU16 P2Kernel.M.zU16 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stageU16) (z:=P2Kernel.M.zU16) (lo:=0) (n:=8)
      P2Kernel.M.sU16k0f0 P2Kernel.M.sU16k0f1 P2Kernel.M.sU16k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stageU16) (z:=P2Kernel.M.zU16) (lo:=8) (n:=8)
      P2Kernel.M.sU16k8f0 P2Kernel.M.sU16k8f1 P2Kernel.M.sU16k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stageU16) (z:=P2Kernel.M.zU16) (lo:=16) (n:=11)
      P2Kernel.M.sU16k16f0 P2Kernel.M.sU16k16f1 P2Kernel.M.sU16k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stageU16) (z:=P2Kernel.M.zU16) (lo:=27) (n:=12)
      P2Kernel.M.sU16k27f0 P2Kernel.M.sU16k27f1 P2Kernel.M.sU16k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stageU16) (z:=P2Kernel.M.zU16) (lo:=39) (n:=12)
      P2Kernel.M.sU16k39f0 P2Kernel.M.sU16k39f1 P2Kernel.M.sU16k39f2 k f (by omega) (by omega) hf
theorem hitU32 : hits P2Kernel.M.stageU32 P2Kernel.M.zU32 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stageU32) (z:=P2Kernel.M.zU32) (lo:=0) (n:=8)
      P2Kernel.M.sU32k0f0 P2Kernel.M.sU32k0f1 P2Kernel.M.sU32k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stageU32) (z:=P2Kernel.M.zU32) (lo:=8) (n:=8)
      P2Kernel.M.sU32k8f0 P2Kernel.M.sU32k8f1 P2Kernel.M.sU32k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stageU32) (z:=P2Kernel.M.zU32) (lo:=16) (n:=11)
      P2Kernel.M.sU32k16f0 P2Kernel.M.sU32k16f1 P2Kernel.M.sU32k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stageU32) (z:=P2Kernel.M.zU32) (lo:=27) (n:=12)
      P2Kernel.M.sU32k27f0 P2Kernel.M.sU32k27f1 P2Kernel.M.sU32k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stageU32) (z:=P2Kernel.M.zU32) (lo:=39) (n:=12)
      P2Kernel.M.sU32k39f0 P2Kernel.M.sU32k39f1 P2Kernel.M.sU32k39f2 k f (by omega) (by omega) hf
theorem hitU64 : hits P2Kernel.M.stageU64 P2Kernel.M.zU64 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 8
  · exact P2.hitSegment (g:=P2Kernel.M.stageU64) (z:=P2Kernel.M.zU64) (lo:=0) (n:=8)
      P2Kernel.M.sU64k0f0 P2Kernel.M.sU64k0f1 P2Kernel.M.sU64k0f2 k f (by omega) (by omega) hf
  by_cases l8 : k < 16
  · exact P2.hitSegment (g:=P2Kernel.M.stageU64) (z:=P2Kernel.M.zU64) (lo:=8) (n:=8)
      P2Kernel.M.sU64k8f0 P2Kernel.M.sU64k8f1 P2Kernel.M.sU64k8f2 k f (by omega) (by omega) hf
  by_cases l16 : k < 27
  · exact P2.hitSegment (g:=P2Kernel.M.stageU64) (z:=P2Kernel.M.zU64) (lo:=16) (n:=11)
      P2Kernel.M.sU64k16f0 P2Kernel.M.sU64k16f1 P2Kernel.M.sU64k16f2 k f (by omega) (by omega) hf
  by_cases l27 : k < 39
  · exact P2.hitSegment (g:=P2Kernel.M.stageU64) (z:=P2Kernel.M.zU64) (lo:=27) (n:=12)
      P2Kernel.M.sU64k27f0 P2Kernel.M.sU64k27f1 P2Kernel.M.sU64k27f2 k f (by omega) (by omega) hf
  exact P2.hitSegment (g:=P2Kernel.M.stageU64) (z:=P2Kernel.M.zU64) (lo:=39) (n:=12)
      P2Kernel.M.sU64k39f0 P2Kernel.M.sU64k39f1 P2Kernel.M.sU64k39f2 k f (by omega) (by omega) hf
end Alias29.PairLite.Tape.P2M

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Menu
open Contacts Paired _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape _root_.Alias29.PairLite.Tape.P2M
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
theorem mediumMiddle : MediumMiddle := by
  intro k
  fin_cases k
  · have h := hitU16
    rw [P2Kernel.M.stageU16, P2Kernel.sharedBroadEq, lightEq, step2] at h
    exact h
  · have h := hitU32
    rw [P2Kernel.M.stageU32, P2Kernel.sharedBroadEq, lightEq, step2] at h
    exact h
  · have h := hitU64
    rw [P2Kernel.M.stageU64, P2Kernel.sharedBroadEq, lightEq, step2] at h
    exact h

theorem mediumDone : MediumChecks := finalMedium mediumMiddle
#print axioms mediumDone
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Menu
