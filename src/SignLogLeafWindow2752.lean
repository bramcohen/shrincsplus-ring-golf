import LowerLeafFirstMark
import SignLogTransport2752

/-! The lower leaf builders and their coefficient helpers on the two signing
images. The main routine uses x1 only to return. Its local calls use x31.
Check that each possible direct successor stays inside the routine, and that
each return instruction uses the appropriate link. -/

namespace Alias29.U2752.SignerLog.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerLeaf (base tailPC)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

/-- The 25 instructions starting at `tailPC` end with the return through x1.
The next 46 words belong to the helper, which returns through x31. -/
def body (l : Layer) (p : Word) : Bool :=
  decide ((base l).toNat ≤ p.toNat ∧ p.toNat < (tailPC l).toNat + 100)

def helper (l : Layer) (p : Word) : Bool :=
  decide ((tailPC l).toNat + 100 ≤ p.toNat ∧ p.toNat < (tailPC l).toNat + 284)

def follows (l : Layer) (p q : Word) : Bool :=
  body l q || (helper l p && helper l q)

def source : Src → Bool
  | .reg r => decide (r ≠ .x1)
  | _ => true

def allowed (l : Layer) (p : Word) : Micro → Bool
  | .alu rd _ a b =>
      decide (rd ≠ .x1 ∧ rd ≠ .x31) && source a && source b && follows l p (p+4)
  | .load _ rd rs _ => decide (rd ≠ .x1 ∧ rd ≠ .x31 ∧ rs ≠ .x1) && follows l p (p+4)
  | .store _ a b _ => decide (a ≠ .x1 ∧ b ≠ .x1) && follows l p (p+4)
  | .branch _ a b off =>
      decide (a ≠ .x1 ∧ b ≠ .x1) && follows l p (p+off) && follows l p (p+4)
  | .jal rd off =>
      (decide (rd = .x0) && follows l p (p+off)) ||
      (decide (rd = .x31) && body l ((p+4) &&& ~~~1#64) && helper l (p+off))
  | .jalr rd rs off =>
      decide (rd = .x0 ∧ off = 0#64) && (decide (rs = .x1) || (decide (rs = .x31) && helper l p))

def checked (l : Layer) (p : Word) (i : Instruction) : Bool :=
  if isEcall i then follows l p (p+4)
  else (classify i).any (allowed l p)

/-- Track the internal return address only while executing the helper. -/
def Inside (l : Layer) (s : MachineState) : Prop :=
  body l s.pc ∨ (helper l s.pc ∧ body l (s.getReg .x31 &&& ~~~1#64))

/-- The installed run takes x1 = 0, an invalid instruction address. There can
be no further fetch on that run once the leaf builder has returned. -/
def Invariant (l : Layer) (s : MachineState) : Prop :=
  s.getReg .x1 = 0 ∧ (s.pc = 0 ∨ Inside l s)

private def scan (l : Layer) (p : ℕ) : List (BitVec 32) → Bool
  | [] => true
  | w :: ws => (decodeInstruction w).any (checked l (BitVec.ofNat 64 p)) && scan l (p+4) ws

private def span (l : Layer) := ((tailPC l).toNat + 284 - (base l).toNat) / 4

private theorem scanned (l : Layer) :
    scan l (base l).toNat ((Signer.image.code.drop (idx (base l))).take (span l)) := by
  cases l <;> decide +kernel

private theorem unchanged (l : Layer) :
    ∀ j < span l, idx (base l) + j < 7964 ∧ idx (base l) + j ∉ changed := by
  cases l <;> decide +kernel

variable {l : Layer} {s : MachineState} {i : Instruction}

private theorem scan_at {xs : List (BitVec 32)} {p j : ℕ} {w : BitVec 32}
    (ok : scan l p xs) (word : xs[j]? = some w) (dec : decodeInstruction w = some i) :
    checked l (BitVec.ofNat 64 (p+4*j)) i := by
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

/-- Only a successful fetch is needed. It implies the instruction is in the
checked window, is unchanged, and satisfies the control-flow test. -/
theorem Invariant.fetched (inv : Invariant l s) (op : fetch Signer.image s = some i) :
    s.pc ≠ 0 ∧ Inside l s ∧ fetch image s = some i ∧ checked l s.pc i := by
  have old := op
  unfold fetch at old
  split at old
  next valid =>
    have nz : s.pc ≠ 0 := by intro e; rw [e] at valid; exact absurd valid.1 (by decide)
    have here := inv.2.resolve_left nz
    have low : 0x1000 ≤ (base l).toNat ∧ (base l).toNat % 4 = 0 := by cases l <;> decide
    have range : (base l).toNat ≤ s.pc.toNat ∧ s.pc.toNat < (tailPC l).toNat + 284 := by
      have sep : (base l).toNat ≤ (tailPC l).toNat := by cases l <;> decide
      simp only [Inside, body, helper, decide_eq_true_eq] at here
      omega
    let j := (s.pc.toNat - (base l).toNat) / 4
    have bound : j < span l := by
      have align : (tailPC l).toNat % 4 = 0 := by cases l <;> decide
      unfold j span
      omega
    have index : idx (base l) + j = idx s.pc := by unfold idx j; omega
    have clear : Clear s.pc := by unfold Clear; rw [← index]; exact unchanged l j bound
    refine ⟨nz, here, (fetch_eq s (fun _ => clear)).trans op, ?_⟩
    cases code : Signer.image.code[(s.pc.toNat - 0x1000) / 4]? with
    | none => simp [code] at old
    | some w =>
      rw [code] at old
      have word : ((Signer.image.code.drop (idx (base l))).take (span l))[j]? = some w := by
        rw [List.getElem?_take_of_lt bound, List.getElem?_drop, index]
        exact code
      have ok := scan_at (scanned l) word old
      rw [show (base l).toNat + 4*j = s.pc.toNat by unfold j; omega, BitVec.ofNat_toNat] at ok
      exact ok
  next => cases old

#print axioms Invariant.fetched
end Alias29.U2752.SignerLog.Leaf
