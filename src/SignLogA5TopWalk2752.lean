import SignLogA5RevealEntry2752
import SignLogHT3Path2752

/-! The HT3 ordinary walk cannot hit an HT2 stop early.
See SignLogA5TopEntry2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

private def walkImage : Image :=
  ⟨(((image.code.set 858 0).set 267 0).set 219 0),image.data⟩

private theorem walkCode : HT3.WalkCode walkImage :=
  ⟨ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl,
   ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.of_take (by decide) (by decide) (by decide) rfl⟩

private theorem fetchWalk {s : MachineState} {op : Instruction} (read : fetch walkImage s = some op) :
    ¬ stop .ht2 s ∧ fetch image s = some op := by
  unfold fetch at read ⊢
  by_cases ok : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0
  · rw [if_pos ok] at read ⊢
    let i := (s.pc.toNat - 0x1000) / 4
    have outside : i ≠ 858 ∧ i ≠ 267 ∧ i ≠ 219 := by
      have invalid (j : ℕ) (hit : j = 858 ∨ j = 267 ∨ j = 219) :
          (match walkImage.code[j]? with
          | some w => decodeInstruction w
          | none => none) = none := by
        rcases hit with rfl|rfl|rfl <;> rfl
      by_contra bad
      have fail := invalid i (by omega)
      have badRead : some op = none := read.symm.trans fail
      cases badRead
    obtain ⟨a,b,c⟩ := outside
    constructor
    · rintro (e|e|e) <;> unfold i at a b c <;> rw [e] at a b c
      · exact a rfl
      · exact b rfl
      · exact c rfl
    · change (match (((image.code.set 858 0).set 267 0).set 219 0)[i]? with
        | some w => decodeInstruction w
        | none => none) = some op at read
      rw [List.getElem?_set_ne (Ne.symm c),List.getElem?_set_ne (Ne.symm b),
        List.getElem?_set_ne (Ne.symm a)] at read
      exact read
  · rw [if_neg ok] at read
    contradiction

private theorem transportWalk (h : Hash) {s t : MachineState} {n c : ℕ}
    (run : Steps walkImage s n c t) :
    Steps image s n c t ∧ Prefix image h (stop .ht2) s t n := by
  induction run with
  | refl => exact ⟨.refl _,.refl⟩
  | @step s u t i n c op step tail ih =>
    obtain ⟨go,same⟩ := fetchWalk op
    exact ⟨.step same step ih.1,by rw [Nat.add_comm n 1]; exact (Prefix.ordinary go same step).trans ih.2⟩

theorem topWalk (h : Hash) {s : MachineState} {r : ℕ}
    (pc : s.pc = 0x1b48) (base : s.getReg .x2 = 0x18d0)
    (hr : r < 412) (row : s.getMem 4352 = HT3.word r) (path : s.getMem 0x1908 = 0x710e0)
    (heap : HT3.Children s) (table : HT3.Table s) :
    ∃ t n c, Steps image s n c t ∧ Prefix image h (stop .ht2) s t n ∧
      TracePrefix h (stop .ht2) s t n [] ∧ n ≤ 5523 ∧ c ≤ 5634 ∧
      HT3.Output r s t ∧ HT3.PathFrame s t := by
  obtain ⟨t,n,c,run,ln,lc,out,fr⟩ :=
    HT3.to_ht2_framed_of_code walkCode pc base hr row path heap table
  obtain ⟨steps,pre⟩ := transportWalk h run
  exact ⟨t,n,c,steps,pre,ordinaryTrace pre steps,ln,lc,out,fr⟩

#print axioms walkCode
#print axioms fetchWalk
#print axioms topWalk
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
