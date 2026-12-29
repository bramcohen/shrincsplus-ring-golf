import SignLogPathCalls2752

/-! Straight-line execution between lower tree stops.
See docs/reduction/SignLogPorts2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 12000

def plain : Micro → Bool
  | .alu .. | .load .. | .store .. => true
  | _ => false

def linear (w : BitVec 32) := (decodeInstruction w).any fun i => (classify i).any plain

variable {s t : MachineState} {n c : ℕ} {ws : List (BitVec 32)} {p : Word}

private theorem inc {m : Micro} (ok : plain m) (step : m.exec s = some t) :
    t.pc = s.pc+4 := by
  cases m <;> simp only [plain] at ok <;> simp only [Micro.exec,Option.some.injEq] at step
  case alu => subst t; rfl
  case load => split at step <;> cases step; rfl
  case store => split at step <;> cases step; rfl
  case branch => contradiction
  case jal => contradiction
  case jalr => contradiction

inductive Quiet (im : Image) (cut : MachineState → Prop) :
    MachineState → MachineState → ℕ → Prop where
  | refl {s : MachineState} : Quiet im cut s s 0
  | step {s u t : MachineState} {n : Nat} {i : Instruction} : ¬ cut s → fetch im s = some i → ordinaryStep s i = some u →
      Quiet im cut u t n → Quiet im cut s t (n+1)

theorem Quiet.sound {cut : MachineState → Prop} (h : Hash) (q : Quiet image cut s t n) :
    Prefix image h cut s t n ∧ TracePrefix h cut s t n [] := by
  induction q with
  | refl => exact ⟨.refl,.refl⟩
  | @step s u t n i go op step _ ih =>
    rw [Nat.add_comm n 1]
    exact ⟨(Prefix.ordinary (h := h) go op step).trans ih.1,
      (TracePrefix.ordinary (h := h) go op step).trans ih.2⟩

theorem linear_prefix {im : Image} (l : Layer)
    (code : CodeAt im p ws) (eq : ws.length = n) (line : ws.all linear)
    (low : 0x3000 ≤ p.toNat) (high : p.toNat + 4*n ≤ 0x6000)
    (pc : s.pc = p) (run : Steps im s n c t) :
    Quiet im (stop l) s t n := by
  induction run generalizing p ws with
  | refl => exact .refl
  | @step s u t i n c op step rest ih =>
    cases ws with
    | nil => cases eq
    | cons w ws =>
      have go : ¬ stop l s := by
        have band : 0x3000 ≤ s.pc.toNat ∧ s.pc.toNat < 0x6000 := by rw [pc]; omega
        rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
      rw [List.all_cons,Bool.and_eq_true] at line
      have test := line.1
      rw [linear,← code.fetch s pc,op,Option.any_some] at test
      have dest : u.pc = p+4 := by
        rw [← pc]
        cases typ : classify i with
        | none => simp [typ] at test
        | some m =>
          rw [typ] at test
          rw [classify_sound typ] at step
          exact inc (m := m) test step
      have shift : (p+4).toNat = p.toNat + 4 := by
        rw [BitVec.toNat_add,show (4 : Word).toNat = 4 from rfl,Nat.mod_eq_of_lt (by omega)]
      exact .step go op step (ih code.tail (Nat.succ.inj eq) line.2 (by omega) (by omega) dest)

end Alias29.U2752.SignerLog.Scan.PathWindow
