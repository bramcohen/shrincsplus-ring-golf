import SignLogTransport2752

/-! Transfer the selected startup path to the failure-log image.
The main interval runs from the tree copy to the seed ECALL. Both
counting and division return into that interval through x1. -/
namespace Alias29.U2752.SignerLog.Startup.Code
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000

private def main (p : Word) := decide (0x1018 ≤ p.toNat ∧ p.toNat < 0x11a4)
private def subroutine (p : Word) := decide (0x1460 ≤ p.toNat ∧ p.toNat < 0x1564)

private def inside (s : MachineState) : Prop :=
  main s.pc ∨ (subroutine s.pc ∧ main (s.getReg .x1 &&& ~~~1#64))

private def follows (p q : Word) := main q || (subroutine p && subroutine q)

/-- Both successors of each branch, and both the callee and return
address of every call, have to be accounted for. -/
private def allowed (p : Word) : Micro → Bool
  | .alu rd .. | .load _ rd .. => decide (rd ≠ .x1) && follows p (p+4)
  | .store .. => follows p (p+4)
  | .branch _ _ _ off => follows p (p+off) && follows p (p+4)
  | .jal rd off => (decide (rd = .x0) && follows p (p+off)) ||
      (decide (rd = .x1) && main ((p+4) &&& ~~~1#64) && subroutine (p+off))
  | .jalr _ rs off => decide (rs = .x1 ∧ off = 0#64) && subroutine p

private def check (p : Word) (i : Instruction) :=
  if isEcall i then decide (p = 0x11a0) else (classify i).any (allowed p)

private def scan (p : Nat) : List (BitVec 32) → Bool
  | [] => true
  | w :: ws => (decodeInstruction w).any (check (BitVec.ofNat 64 p)) && scan (p+4) ws

private def verified (a n : Nat) : Prop :=
  scan a ((Signer.image.code.drop ((a-0x1000)/4)).take n) ∧
  ∀ j < n, (a-0x1000)/4+j < 7964 ∧ (a-0x1000)/4+j ∉ changed

private theorem primary : verified 0x1018 99 := by unfold verified; decide +kernel
private theorem helpers : verified 0x1460 65 := by unfold verified; decide +kernel

variable {s t u : MachineState} {i : Instruction}

private theorem at_word {xs : List (BitVec 32)} {p j : Nat} {w : BitVec 32}
    (ok : scan p xs) (word : xs[j]? = some w) (dec : decodeInstruction w = some i) :
    check (BitVec.ofNat 64 (p+4*j)) i := by
  induction xs generalizing p j with
  | nil => simp at word
  | cons x xs ih =>
    rw [scan,Bool.and_eq_true] at ok
    cases j with
    | zero =>
      have e : x = w := Option.some.inj word
      subst x
      simpa only [dec,Option.any_some,Nat.mul_zero,Nat.add_zero] using ok.1
    | succ j =>
      rw [show p + 4 * (j+1) = p+4 + 4*j by omega]
      exact ih ok.2 word

private theorem in_range {a n : Nat} (ok : verified a n)
    (base : 0x1000 ≤ a) (aligned : a%4 = 0) (lo : a ≤ s.pc.toNat) (hi : s.pc.toNat < a+4*n)
    (op : fetch Signer.image s = some i) : fetch image s = some i ∧ check s.pc i := by
  have old := op
  unfold fetch at old
  split at old
  next valid =>
    let j := (s.pc.toNat-a)/4
    have bound : j < n := by unfold j; omega
    have index : (a-0x1000)/4+j = idx s.pc := by unfold idx j; omega
    have clear : Clear s.pc := by unfold Clear; rw [← index]; exact ok.2 j bound
    refine ⟨(fetch_eq s (fun _ => clear)).trans op,?_⟩
    cases code : Signer.image.code[(s.pc.toNat-0x1000)/4]? with
    | none => simp [code] at old
    | some w =>
      rw [code] at old
      have word : ((Signer.image.code.drop ((a-0x1000)/4)).take n)[j]? = some w := by
        rw [List.getElem?_take_of_lt bound,List.getElem?_drop,index]
        exact code
      have good := at_word ok.1 word old
      rw [show a + 4*j = s.pc.toNat by unfold j; omega,BitVec.ofNat_toNat] at good
      exact good
  next => cases old

private theorem fetched (here : inside s) (op : fetch Signer.image s = some i) :
    fetch image s = some i ∧ check s.pc i := by
  simp only [inside,main,subroutine,decide_eq_true_eq] at here
  rcases here with ⟨lo,hi⟩|⟨⟨lo,hi⟩,_⟩
  · exact in_range primary (by decide) (by decide) lo hi op
  · exact in_range helpers (by decide) (by decide) lo hi op

private theorem link (here : inside s) (helper : subroutine s.pc) :
    main (s.getReg .x1 &&& ~~~1#64) := by
  rcases here with start | call
  · simp only [main,subroutine,decide_eq_true_eq] at start helper
    omega
  · exact call.2

private theorem advance {p : Word} (here : inside s) (go : follows s.pc p)
    (reg : u.getReg .x1 = s.getReg .x1) : inside (u.setPC p) := by
  rw [follows,Bool.or_eq_true,Bool.and_eq_true] at go
  rcases go with body | ⟨fromPC,toPC⟩
  · exact .inl body
  · exact .inr ⟨toPC,by rw [MachineState.getReg_setPC,reg]; exact link here fromPC⟩

private theorem move {m : Micro} (here : inside s) (ok : allowed s.pc m)
    (step : m.exec s = some t) : inside t := by
  cases m <;> simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok <;>
    simp only [Micro.exec,Option.some.injEq] at step
  case alu =>
    subst t
    exact advance here ok.2 (MachineState.getReg_setReg_ne _ _ _ _ ok.1)
  case load =>
    split at step <;> cases step
    exact advance here ok.2 (MachineState.getReg_setReg_ne _ _ _ _ ok.1)
  case store k _ _ _ =>
    split at step <;> cases step
    cases k <;> exact advance here ok rfl
  case branch =>
    subst t
    split
    · exact advance here ok.1 rfl
    · exact advance here ok.2 rfl
  case jal =>
    subst t
    rcases ok with ⟨rfl,go⟩|⟨⟨rfl,ret⟩,dest⟩
    · exact advance here go rfl
    · exact .inr ⟨dest,ret⟩
  case jalr =>
    subst t
    obtain ⟨⟨rfl,rfl⟩,helper⟩ := ok
    rw [BitVec.add_zero]
    exact .inl (link here helper)

/-- This transfer ends before the seed HASH. A return checks the
saved link only while the machine is in a subroutine. -/
theorem from_copy {k c : Nat} (pc : s.pc = 0x1018) (run : Steps Signer.image s k c t) :
    Steps image s k c t := by
  have start : inside s := .inl (by rw [pc]; rfl)
  clear pc
  induction run with
  | refl => exact .refl _
  | @step s u t i k c op step _ ih =>
    obtain ⟨same,ok⟩ := fetched start op
    refine .step same step (ih ?_)
    unfold check at ok
    split at ok
    next h => exact absurd (isEcall_eq h) (ordinaryStep_ne_ecall step)
    next =>
      cases typ : classify i with
      | none => simp [typ] at ok
      | some m =>
        rw [typ] at ok
        rw [classify_sound typ] at step
        exact move start (m := m) ok step

#print axioms from_copy
end Alias29.U2752.SignerLog.Startup.Code
