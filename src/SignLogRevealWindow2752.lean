import SignLogTransport2752

/-! A finite set of intervals closed under ordinary execution.
See docs/reduction/SignLogReveal2752.md. -/
namespace Alias29.U2752.SignerLog.Direct
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

abbrev Windows := List (ℕ × ℕ)

def inside (ws : Windows) (p : Word) : Bool :=
  ws.any fun w => decide (w.1 ≤ p.toNat ∧ p.toNat < w.1 + 4*w.2)

def allowed (ws : Windows) (p : Word) : Micro → Bool
  | .alu .. | .load .. | .store .. => inside ws (p+4)
  | .branch _ _ _ off => inside ws (p+off) && inside ws (p+4)
  | .jal _ off => inside ws (p+off)
  | .jalr .. => false

def checked (ws : Windows) (p : Word) (i : Instruction) : Bool :=
  if isEcall i then true else (classify i).any (allowed ws p)

abbrev Test := Word → Instruction → Bool

def scan (test : Test) (p : ℕ) : List (BitVec 32) → Bool
  | [] => true
  | w :: rest =>
    (decodeInstruction w).any (test (BitVec.ofNat 64 p)) && scan test (p+4) rest

def offset (a : ℕ) := (a - 0x1000) / 4

def valid (test : Test) (w : ℕ × ℕ) : Bool :=
  decide (0x1000 ≤ w.1 ∧ w.1 % 4 = 0 ∧
    ∀ j < w.2, offset w.1 + j < 7964 ∧ offset w.1 + j ∉ changed) &&
    scan test w.1 ((Signer.image.code.drop (offset w.1)).take w.2)

variable {ws : Windows} {test : Test} {s t : MachineState} {i : Instruction}

private theorem scan_at {xs : List (BitVec 32)} {p j : ℕ} {w : BitVec 32}
    (ok : scan test p xs) (word : xs[j]? = some w) (dec : decodeInstruction w = some i) :
    test (BitVec.ofNat 64 (p+4*j)) i := by
  induction xs generalizing p j with
  | nil => simp at word
  | cons x xs ih =>
    rw [scan, Bool.and_eq_true] at ok
    cases j with
    | zero =>
      have e : x = w := Option.some.inj word
      subst x
      simpa only [dec, Option.any_some, Nat.mul_zero, Nat.add_zero] using ok.1
    | succ j =>
      rw [show p + 4 * (j+1) = p+4 + 4*j by omega]
      exact ih ok.2 word

theorem fetched (ok : ws.all (valid test)) (here : inside ws s.pc)
    (op : fetch Signer.image s = some i) : fetch image s = some i ∧ test s.pc i := by
  rw [inside,List.any_eq_true] at here
  obtain ⟨w,mem,range⟩ := here
  rw [decide_eq_true_eq] at range
  have h := List.all_eq_true.mp ok w mem
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨low,align,clear⟩,cert⟩ := h
  have old := op
  unfold fetch at old
  split at old
  next good =>
    let j := (s.pc.toNat - w.1) / 4
    have bound : j < w.2 := by unfold j; omega
    have index : offset w.1 + j = idx s.pc := by unfold offset idx j; omega
    have unchanged : Clear s.pc := by unfold Clear; rw [← index]; exact clear j bound
    refine ⟨(fetch_eq s (fun _ => unchanged)).trans op,?_⟩
    cases code : Signer.image.code[(s.pc.toNat - 0x1000) / 4]? with
    | none => simp [code] at old
    | some x =>
      rw [code] at old
      have word : ((Signer.image.code.drop (offset w.1)).take w.2)[j]? = some x := by
        rw [List.getElem?_take_of_lt bound,List.getElem?_drop,index]
        exact code
      have pass := scan_at cert word old
      rw [show w.1 + 4*j = s.pc.toNat by unfold j; omega,BitVec.ofNat_toNat] at pass
      exact pass
  next => cases old

private theorem move {m : Micro} (ok : allowed ws s.pc m) (step : m.exec s = some t) :
    inside ws t.pc := by
  cases m <;> simp only [allowed,Bool.and_eq_true] at ok <;>
    simp only [Micro.exec,Option.some.injEq] at step
  case alu => subst t; exact ok
  case load =>
    split at step
    · cases step; exact ok
    · contradiction
  case store =>
    split at step
    · cases step; exact ok
    · contradiction
  case branch =>
    subst t
    split
    · exact ok.1
    · exact ok.2
  case jal => subst t; exact ok
  case jalr => contradiction

theorem transport {n c : ℕ} (ok : ws.all (valid (checked ws))) (here : inside ws s.pc)
    (run : Steps Signer.image s n c t) : Steps image s n c t := by
  induction run with
  | refl => exact .refl _
  | @step s u t i n c op step _ ih =>
    obtain ⟨same,check⟩ := fetched ok here op
    refine .step (i := i) same step (ih ?_)
    unfold checked at check
    split at check
    next h => exact absurd (isEcall_eq h) (ordinaryStep_ne_ecall step)
    next =>
      cases typ : classify i with
      | none => simp [typ] at check
      | some m =>
        rw [typ] at check
        rw [classify_sound typ] at step
        exact move (m := m) check step

end Alias29.U2752.SignerLog.Direct
