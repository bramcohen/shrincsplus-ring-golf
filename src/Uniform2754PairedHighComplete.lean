import Uniform2754PairedHighBoundary
import Uniform2754PairedHighJoin
import Uniform2754PairedHighStep9
import Uniform2754PairedHighStep8
import Uniform2754PairedHighStep7
import Uniform2754PairedHighStep6
import Uniform2754PairedHighStep5
import Uniform2754PairedHighStep4
import Uniform2754PairedHighStep3
import Uniform2754PairedHighStep2
import Uniform2754PairedHighStepU16
import Uniform2754PairedHighStepU32
import Uniform2754PairedHighStepU64

namespace Alias29.PairLite.Tape.P2
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
theorem step10base : P2Kernel.w10 = wideRoll registered 16 73 1 := step10
theorem lightEq (u b q : ℕ) (B : Rates) :
    P2Kernel.fastBroad u b q B = broad registered u b q B := fastBroadEq u b q B
theorem hit9 : hits P2Kernel.stage9 P2Kernel.z9 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 6
  · exact hitSegment (g:=P2Kernel.stage9) (z:=P2Kernel.z9) (lo:=0) (n:=6)
      P2Kernel.s9k0f0 P2Kernel.s9k0f1 P2Kernel.s9k0f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 12
  · exact hitSegment (g:=P2Kernel.stage9) (z:=P2Kernel.z9) (lo:=6) (n:=6)
      P2Kernel.s9k6f0 P2Kernel.s9k6f1 P2Kernel.s9k6f2 k f (by omega) (by omega) hf
  by_cases l12 : k < 18
  · exact hitSegment (g:=P2Kernel.stage9) (z:=P2Kernel.z9) (lo:=12) (n:=6)
      P2Kernel.s9k12f0 P2Kernel.s9k12f1 P2Kernel.s9k12f2 k f (by omega) (by omega) hf
  by_cases l18 : k < 24
  · exact hitSegment (g:=P2Kernel.stage9) (z:=P2Kernel.z9) (lo:=18) (n:=6)
      P2Kernel.s9k18f0 P2Kernel.s9k18f1 P2Kernel.s9k18f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 33
  · exact hitSegment (g:=P2Kernel.stage9) (z:=P2Kernel.z9) (lo:=24) (n:=9)
      P2Kernel.s9k24f0 P2Kernel.s9k24f1 P2Kernel.s9k24f2 k f (by omega) (by omega) hf
  by_cases l33 : k < 42
  · exact hitSegment (g:=P2Kernel.stage9) (z:=P2Kernel.z9) (lo:=33) (n:=9)
      P2Kernel.s9k33f0 P2Kernel.s9k33f1 P2Kernel.s9k33f2 k f (by omega) (by omega) hf
  by_cases l42 : k < 56
  · exact hitSegment (g:=P2Kernel.stage9) (z:=P2Kernel.z9) (lo:=42) (n:=14)
      P2Kernel.s9k42f0 P2Kernel.s9k42f1 P2Kernel.s9k42f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.stage9) (z:=P2Kernel.z9) (lo:=56) (n:=18)
      P2Kernel.s9k56f0 P2Kernel.s9k56f1 P2Kernel.s9k56f2 k f (by omega) (by omega) hf
theorem step9 : P2Kernel.w9 = wideRoll registered 16 73 2 := by
  change cached P2Kernel.stage9 P2Kernel.z9 = _
  rw [exactCache hit9, P2Kernel.stage9, P2Kernel.sharedBroadEq, lightEq, step10base]
  rfl
theorem hit8 : hits P2Kernel.stage8 P2Kernel.z8 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 6
  · exact hitSegment (g:=P2Kernel.stage8) (z:=P2Kernel.z8) (lo:=0) (n:=6)
      P2Kernel.s8k0f0 P2Kernel.s8k0f1 P2Kernel.s8k0f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 12
  · exact hitSegment (g:=P2Kernel.stage8) (z:=P2Kernel.z8) (lo:=6) (n:=6)
      P2Kernel.s8k6f0 P2Kernel.s8k6f1 P2Kernel.s8k6f2 k f (by omega) (by omega) hf
  by_cases l12 : k < 18
  · exact hitSegment (g:=P2Kernel.stage8) (z:=P2Kernel.z8) (lo:=12) (n:=6)
      P2Kernel.s8k12f0 P2Kernel.s8k12f1 P2Kernel.s8k12f2 k f (by omega) (by omega) hf
  by_cases l18 : k < 24
  · exact hitSegment (g:=P2Kernel.stage8) (z:=P2Kernel.z8) (lo:=18) (n:=6)
      P2Kernel.s8k18f0 P2Kernel.s8k18f1 P2Kernel.s8k18f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 33
  · exact hitSegment (g:=P2Kernel.stage8) (z:=P2Kernel.z8) (lo:=24) (n:=9)
      P2Kernel.s8k24f0 P2Kernel.s8k24f1 P2Kernel.s8k24f2 k f (by omega) (by omega) hf
  by_cases l33 : k < 42
  · exact hitSegment (g:=P2Kernel.stage8) (z:=P2Kernel.z8) (lo:=33) (n:=9)
      P2Kernel.s8k33f0 P2Kernel.s8k33f1 P2Kernel.s8k33f2 k f (by omega) (by omega) hf
  by_cases l42 : k < 56
  · exact hitSegment (g:=P2Kernel.stage8) (z:=P2Kernel.z8) (lo:=42) (n:=14)
      P2Kernel.s8k42f0 P2Kernel.s8k42f1 P2Kernel.s8k42f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.stage8) (z:=P2Kernel.z8) (lo:=56) (n:=18)
      P2Kernel.s8k56f0 P2Kernel.s8k56f1 P2Kernel.s8k56f2 k f (by omega) (by omega) hf
theorem step8 : P2Kernel.w8 = wideRoll registered 16 73 3 := by
  change cached P2Kernel.stage8 P2Kernel.z8 = _
  rw [exactCache hit8, P2Kernel.stage8, P2Kernel.sharedBroadEq, lightEq, step9]
  rfl
theorem hit7 : hits P2Kernel.stage7 P2Kernel.z7 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 6
  · exact hitSegment (g:=P2Kernel.stage7) (z:=P2Kernel.z7) (lo:=0) (n:=6)
      P2Kernel.s7k0f0 P2Kernel.s7k0f1 P2Kernel.s7k0f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 12
  · exact hitSegment (g:=P2Kernel.stage7) (z:=P2Kernel.z7) (lo:=6) (n:=6)
      P2Kernel.s7k6f0 P2Kernel.s7k6f1 P2Kernel.s7k6f2 k f (by omega) (by omega) hf
  by_cases l12 : k < 18
  · exact hitSegment (g:=P2Kernel.stage7) (z:=P2Kernel.z7) (lo:=12) (n:=6)
      P2Kernel.s7k12f0 P2Kernel.s7k12f1 P2Kernel.s7k12f2 k f (by omega) (by omega) hf
  by_cases l18 : k < 24
  · exact hitSegment (g:=P2Kernel.stage7) (z:=P2Kernel.z7) (lo:=18) (n:=6)
      P2Kernel.s7k18f0 P2Kernel.s7k18f1 P2Kernel.s7k18f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 33
  · exact hitSegment (g:=P2Kernel.stage7) (z:=P2Kernel.z7) (lo:=24) (n:=9)
      P2Kernel.s7k24f0 P2Kernel.s7k24f1 P2Kernel.s7k24f2 k f (by omega) (by omega) hf
  by_cases l33 : k < 42
  · exact hitSegment (g:=P2Kernel.stage7) (z:=P2Kernel.z7) (lo:=33) (n:=9)
      P2Kernel.s7k33f0 P2Kernel.s7k33f1 P2Kernel.s7k33f2 k f (by omega) (by omega) hf
  by_cases l42 : k < 56
  · exact hitSegment (g:=P2Kernel.stage7) (z:=P2Kernel.z7) (lo:=42) (n:=14)
      P2Kernel.s7k42f0 P2Kernel.s7k42f1 P2Kernel.s7k42f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.stage7) (z:=P2Kernel.z7) (lo:=56) (n:=18)
      P2Kernel.s7k56f0 P2Kernel.s7k56f1 P2Kernel.s7k56f2 k f (by omega) (by omega) hf
theorem step7 : P2Kernel.w7 = wideRoll registered 16 73 4 := by
  change cached P2Kernel.stage7 P2Kernel.z7 = _
  rw [exactCache hit7, P2Kernel.stage7, P2Kernel.sharedBroadEq, lightEq, step8]
  rfl
theorem hit6 : hits P2Kernel.stage6 P2Kernel.z6 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 6
  · exact hitSegment (g:=P2Kernel.stage6) (z:=P2Kernel.z6) (lo:=0) (n:=6)
      P2Kernel.s6k0f0 P2Kernel.s6k0f1 P2Kernel.s6k0f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 12
  · exact hitSegment (g:=P2Kernel.stage6) (z:=P2Kernel.z6) (lo:=6) (n:=6)
      P2Kernel.s6k6f0 P2Kernel.s6k6f1 P2Kernel.s6k6f2 k f (by omega) (by omega) hf
  by_cases l12 : k < 18
  · exact hitSegment (g:=P2Kernel.stage6) (z:=P2Kernel.z6) (lo:=12) (n:=6)
      P2Kernel.s6k12f0 P2Kernel.s6k12f1 P2Kernel.s6k12f2 k f (by omega) (by omega) hf
  by_cases l18 : k < 24
  · exact hitSegment (g:=P2Kernel.stage6) (z:=P2Kernel.z6) (lo:=18) (n:=6)
      P2Kernel.s6k18f0 P2Kernel.s6k18f1 P2Kernel.s6k18f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 33
  · exact hitSegment (g:=P2Kernel.stage6) (z:=P2Kernel.z6) (lo:=24) (n:=9)
      P2Kernel.s6k24f0 P2Kernel.s6k24f1 P2Kernel.s6k24f2 k f (by omega) (by omega) hf
  by_cases l33 : k < 42
  · exact hitSegment (g:=P2Kernel.stage6) (z:=P2Kernel.z6) (lo:=33) (n:=9)
      P2Kernel.s6k33f0 P2Kernel.s6k33f1 P2Kernel.s6k33f2 k f (by omega) (by omega) hf
  by_cases l42 : k < 56
  · exact hitSegment (g:=P2Kernel.stage6) (z:=P2Kernel.z6) (lo:=42) (n:=14)
      P2Kernel.s6k42f0 P2Kernel.s6k42f1 P2Kernel.s6k42f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.stage6) (z:=P2Kernel.z6) (lo:=56) (n:=18)
      P2Kernel.s6k56f0 P2Kernel.s6k56f1 P2Kernel.s6k56f2 k f (by omega) (by omega) hf
theorem step6 : P2Kernel.w6 = wideRoll registered 16 73 5 := by
  change cached P2Kernel.stage6 P2Kernel.z6 = _
  rw [exactCache hit6, P2Kernel.stage6, P2Kernel.sharedBroadEq, lightEq, step7]
  rfl
theorem hit5 : hits P2Kernel.stage5 P2Kernel.z5 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 6
  · exact hitSegment (g:=P2Kernel.stage5) (z:=P2Kernel.z5) (lo:=0) (n:=6)
      P2Kernel.s5k0f0 P2Kernel.s5k0f1 P2Kernel.s5k0f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 12
  · exact hitSegment (g:=P2Kernel.stage5) (z:=P2Kernel.z5) (lo:=6) (n:=6)
      P2Kernel.s5k6f0 P2Kernel.s5k6f1 P2Kernel.s5k6f2 k f (by omega) (by omega) hf
  by_cases l12 : k < 18
  · exact hitSegment (g:=P2Kernel.stage5) (z:=P2Kernel.z5) (lo:=12) (n:=6)
      P2Kernel.s5k12f0 P2Kernel.s5k12f1 P2Kernel.s5k12f2 k f (by omega) (by omega) hf
  by_cases l18 : k < 24
  · exact hitSegment (g:=P2Kernel.stage5) (z:=P2Kernel.z5) (lo:=18) (n:=6)
      P2Kernel.s5k18f0 P2Kernel.s5k18f1 P2Kernel.s5k18f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 33
  · exact hitSegment (g:=P2Kernel.stage5) (z:=P2Kernel.z5) (lo:=24) (n:=9)
      P2Kernel.s5k24f0 P2Kernel.s5k24f1 P2Kernel.s5k24f2 k f (by omega) (by omega) hf
  by_cases l33 : k < 42
  · exact hitSegment (g:=P2Kernel.stage5) (z:=P2Kernel.z5) (lo:=33) (n:=9)
      P2Kernel.s5k33f0 P2Kernel.s5k33f1 P2Kernel.s5k33f2 k f (by omega) (by omega) hf
  by_cases l42 : k < 56
  · exact hitSegment (g:=P2Kernel.stage5) (z:=P2Kernel.z5) (lo:=42) (n:=14)
      P2Kernel.s5k42f0 P2Kernel.s5k42f1 P2Kernel.s5k42f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.stage5) (z:=P2Kernel.z5) (lo:=56) (n:=18)
      P2Kernel.s5k56f0 P2Kernel.s5k56f1 P2Kernel.s5k56f2 k f (by omega) (by omega) hf
theorem step5 : P2Kernel.w5 = wideRoll registered 16 73 6 := by
  change cached P2Kernel.stage5 P2Kernel.z5 = _
  rw [exactCache hit5, P2Kernel.stage5, P2Kernel.sharedBroadEq, lightEq, step6]
  rfl
theorem hit4 : hits P2Kernel.stage4 P2Kernel.z4 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 6
  · exact hitSegment (g:=P2Kernel.stage4) (z:=P2Kernel.z4) (lo:=0) (n:=6)
      P2Kernel.s4k0f0 P2Kernel.s4k0f1 P2Kernel.s4k0f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 12
  · exact hitSegment (g:=P2Kernel.stage4) (z:=P2Kernel.z4) (lo:=6) (n:=6)
      P2Kernel.s4k6f0 P2Kernel.s4k6f1 P2Kernel.s4k6f2 k f (by omega) (by omega) hf
  by_cases l12 : k < 18
  · exact hitSegment (g:=P2Kernel.stage4) (z:=P2Kernel.z4) (lo:=12) (n:=6)
      P2Kernel.s4k12f0 P2Kernel.s4k12f1 P2Kernel.s4k12f2 k f (by omega) (by omega) hf
  by_cases l18 : k < 24
  · exact hitSegment (g:=P2Kernel.stage4) (z:=P2Kernel.z4) (lo:=18) (n:=6)
      P2Kernel.s4k18f0 P2Kernel.s4k18f1 P2Kernel.s4k18f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 33
  · exact hitSegment (g:=P2Kernel.stage4) (z:=P2Kernel.z4) (lo:=24) (n:=9)
      P2Kernel.s4k24f0 P2Kernel.s4k24f1 P2Kernel.s4k24f2 k f (by omega) (by omega) hf
  by_cases l33 : k < 42
  · exact hitSegment (g:=P2Kernel.stage4) (z:=P2Kernel.z4) (lo:=33) (n:=9)
      P2Kernel.s4k33f0 P2Kernel.s4k33f1 P2Kernel.s4k33f2 k f (by omega) (by omega) hf
  by_cases l42 : k < 56
  · exact hitSegment (g:=P2Kernel.stage4) (z:=P2Kernel.z4) (lo:=42) (n:=14)
      P2Kernel.s4k42f0 P2Kernel.s4k42f1 P2Kernel.s4k42f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.stage4) (z:=P2Kernel.z4) (lo:=56) (n:=18)
      P2Kernel.s4k56f0 P2Kernel.s4k56f1 P2Kernel.s4k56f2 k f (by omega) (by omega) hf
theorem step4 : P2Kernel.w4 = wideRoll registered 16 73 7 := by
  change cached P2Kernel.stage4 P2Kernel.z4 = _
  rw [exactCache hit4, P2Kernel.stage4, P2Kernel.sharedBroadEq, lightEq, step5]
  rfl
theorem hit3 : hits P2Kernel.stage3 P2Kernel.z3 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 6
  · exact hitSegment (g:=P2Kernel.stage3) (z:=P2Kernel.z3) (lo:=0) (n:=6)
      P2Kernel.s3k0f0 P2Kernel.s3k0f1 P2Kernel.s3k0f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 12
  · exact hitSegment (g:=P2Kernel.stage3) (z:=P2Kernel.z3) (lo:=6) (n:=6)
      P2Kernel.s3k6f0 P2Kernel.s3k6f1 P2Kernel.s3k6f2 k f (by omega) (by omega) hf
  by_cases l12 : k < 18
  · exact hitSegment (g:=P2Kernel.stage3) (z:=P2Kernel.z3) (lo:=12) (n:=6)
      P2Kernel.s3k12f0 P2Kernel.s3k12f1 P2Kernel.s3k12f2 k f (by omega) (by omega) hf
  by_cases l18 : k < 24
  · exact hitSegment (g:=P2Kernel.stage3) (z:=P2Kernel.z3) (lo:=18) (n:=6)
      P2Kernel.s3k18f0 P2Kernel.s3k18f1 P2Kernel.s3k18f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 33
  · exact hitSegment (g:=P2Kernel.stage3) (z:=P2Kernel.z3) (lo:=24) (n:=9)
      P2Kernel.s3k24f0 P2Kernel.s3k24f1 P2Kernel.s3k24f2 k f (by omega) (by omega) hf
  by_cases l33 : k < 42
  · exact hitSegment (g:=P2Kernel.stage3) (z:=P2Kernel.z3) (lo:=33) (n:=9)
      P2Kernel.s3k33f0 P2Kernel.s3k33f1 P2Kernel.s3k33f2 k f (by omega) (by omega) hf
  by_cases l42 : k < 56
  · exact hitSegment (g:=P2Kernel.stage3) (z:=P2Kernel.z3) (lo:=42) (n:=14)
      P2Kernel.s3k42f0 P2Kernel.s3k42f1 P2Kernel.s3k42f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.stage3) (z:=P2Kernel.z3) (lo:=56) (n:=18)
      P2Kernel.s3k56f0 P2Kernel.s3k56f1 P2Kernel.s3k56f2 k f (by omega) (by omega) hf
theorem step3 : P2Kernel.w3 = wideRoll registered 16 73 8 := by
  change cached P2Kernel.stage3 P2Kernel.z3 = _
  rw [exactCache hit3, P2Kernel.stage3, P2Kernel.sharedBroadEq, lightEq, step4]
  rfl
theorem hit2 : hits P2Kernel.stage2 P2Kernel.z2 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 6
  · exact hitSegment (g:=P2Kernel.stage2) (z:=P2Kernel.z2) (lo:=0) (n:=6)
      P2Kernel.s2k0f0 P2Kernel.s2k0f1 P2Kernel.s2k0f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 12
  · exact hitSegment (g:=P2Kernel.stage2) (z:=P2Kernel.z2) (lo:=6) (n:=6)
      P2Kernel.s2k6f0 P2Kernel.s2k6f1 P2Kernel.s2k6f2 k f (by omega) (by omega) hf
  by_cases l12 : k < 18
  · exact hitSegment (g:=P2Kernel.stage2) (z:=P2Kernel.z2) (lo:=12) (n:=6)
      P2Kernel.s2k12f0 P2Kernel.s2k12f1 P2Kernel.s2k12f2 k f (by omega) (by omega) hf
  by_cases l18 : k < 24
  · exact hitSegment (g:=P2Kernel.stage2) (z:=P2Kernel.z2) (lo:=18) (n:=6)
      P2Kernel.s2k18f0 P2Kernel.s2k18f1 P2Kernel.s2k18f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 33
  · exact hitSegment (g:=P2Kernel.stage2) (z:=P2Kernel.z2) (lo:=24) (n:=9)
      P2Kernel.s2k24f0 P2Kernel.s2k24f1 P2Kernel.s2k24f2 k f (by omega) (by omega) hf
  by_cases l33 : k < 42
  · exact hitSegment (g:=P2Kernel.stage2) (z:=P2Kernel.z2) (lo:=33) (n:=9)
      P2Kernel.s2k33f0 P2Kernel.s2k33f1 P2Kernel.s2k33f2 k f (by omega) (by omega) hf
  by_cases l42 : k < 56
  · exact hitSegment (g:=P2Kernel.stage2) (z:=P2Kernel.z2) (lo:=42) (n:=14)
      P2Kernel.s2k42f0 P2Kernel.s2k42f1 P2Kernel.s2k42f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.stage2) (z:=P2Kernel.z2) (lo:=56) (n:=18)
      P2Kernel.s2k56f0 P2Kernel.s2k56f1 P2Kernel.s2k56f2 k f (by omega) (by omega) hf
theorem step2 : P2Kernel.w2 = wideRoll registered 16 73 9 := by
  change cached P2Kernel.stage2 P2Kernel.z2 = _
  rw [exactCache hit2, P2Kernel.stage2, P2Kernel.sharedBroadEq, lightEq, step3]
  rfl
theorem hitU16 : hits P2Kernel.stageU16 P2Kernel.zU16 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 6
  · exact hitSegment (g:=P2Kernel.stageU16) (z:=P2Kernel.zU16) (lo:=0) (n:=6)
      P2Kernel.sU16k0f0 P2Kernel.sU16k0f1 P2Kernel.sU16k0f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 12
  · exact hitSegment (g:=P2Kernel.stageU16) (z:=P2Kernel.zU16) (lo:=6) (n:=6)
      P2Kernel.sU16k6f0 P2Kernel.sU16k6f1 P2Kernel.sU16k6f2 k f (by omega) (by omega) hf
  by_cases l12 : k < 18
  · exact hitSegment (g:=P2Kernel.stageU16) (z:=P2Kernel.zU16) (lo:=12) (n:=6)
      P2Kernel.sU16k12f0 P2Kernel.sU16k12f1 P2Kernel.sU16k12f2 k f (by omega) (by omega) hf
  by_cases l18 : k < 24
  · exact hitSegment (g:=P2Kernel.stageU16) (z:=P2Kernel.zU16) (lo:=18) (n:=6)
      P2Kernel.sU16k18f0 P2Kernel.sU16k18f1 P2Kernel.sU16k18f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 33
  · exact hitSegment (g:=P2Kernel.stageU16) (z:=P2Kernel.zU16) (lo:=24) (n:=9)
      P2Kernel.sU16k24f0 P2Kernel.sU16k24f1 P2Kernel.sU16k24f2 k f (by omega) (by omega) hf
  by_cases l33 : k < 42
  · exact hitSegment (g:=P2Kernel.stageU16) (z:=P2Kernel.zU16) (lo:=33) (n:=9)
      P2Kernel.sU16k33f0 P2Kernel.sU16k33f1 P2Kernel.sU16k33f2 k f (by omega) (by omega) hf
  by_cases l42 : k < 56
  · exact hitSegment (g:=P2Kernel.stageU16) (z:=P2Kernel.zU16) (lo:=42) (n:=14)
      P2Kernel.sU16k42f0 P2Kernel.sU16k42f1 P2Kernel.sU16k42f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.stageU16) (z:=P2Kernel.zU16) (lo:=56) (n:=18)
      P2Kernel.sU16k56f0 P2Kernel.sU16k56f1 P2Kernel.sU16k56f2 k f (by omega) (by omega) hf
theorem hitU32 : hits P2Kernel.stageU32 P2Kernel.zU32 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 6
  · exact hitSegment (g:=P2Kernel.stageU32) (z:=P2Kernel.zU32) (lo:=0) (n:=6)
      P2Kernel.sU32k0f0 P2Kernel.sU32k0f1 P2Kernel.sU32k0f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 12
  · exact hitSegment (g:=P2Kernel.stageU32) (z:=P2Kernel.zU32) (lo:=6) (n:=6)
      P2Kernel.sU32k6f0 P2Kernel.sU32k6f1 P2Kernel.sU32k6f2 k f (by omega) (by omega) hf
  by_cases l12 : k < 18
  · exact hitSegment (g:=P2Kernel.stageU32) (z:=P2Kernel.zU32) (lo:=12) (n:=6)
      P2Kernel.sU32k12f0 P2Kernel.sU32k12f1 P2Kernel.sU32k12f2 k f (by omega) (by omega) hf
  by_cases l18 : k < 24
  · exact hitSegment (g:=P2Kernel.stageU32) (z:=P2Kernel.zU32) (lo:=18) (n:=6)
      P2Kernel.sU32k18f0 P2Kernel.sU32k18f1 P2Kernel.sU32k18f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 33
  · exact hitSegment (g:=P2Kernel.stageU32) (z:=P2Kernel.zU32) (lo:=24) (n:=9)
      P2Kernel.sU32k24f0 P2Kernel.sU32k24f1 P2Kernel.sU32k24f2 k f (by omega) (by omega) hf
  by_cases l33 : k < 42
  · exact hitSegment (g:=P2Kernel.stageU32) (z:=P2Kernel.zU32) (lo:=33) (n:=9)
      P2Kernel.sU32k33f0 P2Kernel.sU32k33f1 P2Kernel.sU32k33f2 k f (by omega) (by omega) hf
  by_cases l42 : k < 56
  · exact hitSegment (g:=P2Kernel.stageU32) (z:=P2Kernel.zU32) (lo:=42) (n:=14)
      P2Kernel.sU32k42f0 P2Kernel.sU32k42f1 P2Kernel.sU32k42f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.stageU32) (z:=P2Kernel.zU32) (lo:=56) (n:=18)
      P2Kernel.sU32k56f0 P2Kernel.sU32k56f1 P2Kernel.sU32k56f2 k f (by omega) (by omega) hf
theorem hitU64 : hits P2Kernel.stageU64 P2Kernel.zU64 = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  rw [List.mem_range] at hk hf
  by_cases l0 : k < 6
  · exact hitSegment (g:=P2Kernel.stageU64) (z:=P2Kernel.zU64) (lo:=0) (n:=6)
      P2Kernel.sU64k0f0 P2Kernel.sU64k0f1 P2Kernel.sU64k0f2 k f (by omega) (by omega) hf
  by_cases l6 : k < 12
  · exact hitSegment (g:=P2Kernel.stageU64) (z:=P2Kernel.zU64) (lo:=6) (n:=6)
      P2Kernel.sU64k6f0 P2Kernel.sU64k6f1 P2Kernel.sU64k6f2 k f (by omega) (by omega) hf
  by_cases l12 : k < 18
  · exact hitSegment (g:=P2Kernel.stageU64) (z:=P2Kernel.zU64) (lo:=12) (n:=6)
      P2Kernel.sU64k12f0 P2Kernel.sU64k12f1 P2Kernel.sU64k12f2 k f (by omega) (by omega) hf
  by_cases l18 : k < 24
  · exact hitSegment (g:=P2Kernel.stageU64) (z:=P2Kernel.zU64) (lo:=18) (n:=6)
      P2Kernel.sU64k18f0 P2Kernel.sU64k18f1 P2Kernel.sU64k18f2 k f (by omega) (by omega) hf
  by_cases l24 : k < 33
  · exact hitSegment (g:=P2Kernel.stageU64) (z:=P2Kernel.zU64) (lo:=24) (n:=9)
      P2Kernel.sU64k24f0 P2Kernel.sU64k24f1 P2Kernel.sU64k24f2 k f (by omega) (by omega) hf
  by_cases l33 : k < 42
  · exact hitSegment (g:=P2Kernel.stageU64) (z:=P2Kernel.zU64) (lo:=33) (n:=9)
      P2Kernel.sU64k33f0 P2Kernel.sU64k33f1 P2Kernel.sU64k33f2 k f (by omega) (by omega) hf
  by_cases l42 : k < 56
  · exact hitSegment (g:=P2Kernel.stageU64) (z:=P2Kernel.zU64) (lo:=42) (n:=14)
      P2Kernel.sU64k42f0 P2Kernel.sU64k42f1 P2Kernel.sU64k42f2 k f (by omega) (by omega) hf
  exact hitSegment (g:=P2Kernel.stageU64) (z:=P2Kernel.zU64) (lo:=56) (n:=18)
      P2Kernel.sU64k56f0 P2Kernel.sU64k56f1 P2Kernel.sU64k56f2 k f (by omega) (by omega) hf
end Alias29.PairLite.Tape.P2

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
open Contacts Paired _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape _root_.Alias29.PairLite.Tape.P2
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
theorem wideMiddle : WideMiddle := by
  intro k
  fin_cases k
  · have h := hitU16
    rw [P2Kernel.stageU16, P2Kernel.sharedBroadEq, lightEq, step2] at h
    exact h
  · have h := hitU32
    rw [P2Kernel.stageU32, P2Kernel.sharedBroadEq, lightEq, step2] at h
    exact h
  · have h := hitU64
    rw [P2Kernel.stageU64, P2Kernel.sharedBroadEq, lightEq, step2] at h
    exact h

theorem wideDone : WideChecks := finalWide wideMiddle
#print axioms wideDone
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
