import HT3RootSigner2752
import SignSelectedSetup

/-! Identify the signer's tokens and live scan marks from the incoming
root memory, then carry all 822 saved records through both count calls. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (First)
open TopBatch (prepared)
open Signer (image)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1600000

variable {s t entry : MachineState} {m n i j : Nat} {ra : Word}
variable {input : ShrincsGolf.Input legacy2752.sizes .sign}

def mark (s : MachineState) (i j : Nat) :=
  Signer.TopTokens.mark (Signer.Scan.chosenPair (chosen s i j))

structure Workspace (entry s : MachineState) : Prop where
  state : s.getReg .x2 = 0x18d0
  frame : ∀ a, Signer.Scan.StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
    s.getMem a = entry.getMem a

theorem Copied.tokens (out : Copied s t i j) (v : Readable s i j) :
    Signer.TopTokens.pair t = Signer.Scan.chosenPair (chosen s i j) := by
  have sel := Signer.SaveTop.selected (s := chosen s i j) v
  have l := out.saved 2 (by decide) (by decide)
  have r := out.saved 3 (by decide) (by decide)
  unfold sources at l r
  rw [Signer.Scan.chosenPair,sel.left,sel.right]
  exact congrArg₂ Prod.mk
    (congrArg₂ Signer.TopTokens.child l.low l.high)
    (congrArg₂ Signer.TopTokens.child r.low r.high)

theorem Accepted.chosen (out : Accepted s t ra m n i j)
    (v : Readable s i j) (w : Workspace entry s) :
    Signer.Scan.Chosen entry (mark s i j) t := by
  refine ⟨(out.regs _ (by decide)).trans w.state,?_,?_,?_⟩
  · rw [out.source]; exact v
  · unfold mark Signer.Scan.chosenPair
    simp only [out.x17,out.x18,MachineState.getMem,out.mem]
    rfl
  · intro a valid
    rw [MachineState.getMem,out.mem]
    exact w.frame a valid

theorem counts (h : Ready s 0x5808 0x1010 m n) (first : First (prepared s) m n i j)
    (v : Readable s i j) (w : Workspace (initialState legacy2752 .sign input) s) :
    ∃ t k c, k ≤ successCost n i j + 51861 ∧ c ≤ successCost n i j + 51879 ∧
      Steps image s k c t ∧ (∃ start, Signer.Counts.Done start t) ∧
      (∀ x, 2 ≤ x → x < 824 → Signer.SaveTop.Saved s t (sources s i j) x) ∧
      Signer.Scan.Counted (initialState legacy2752 .sign input) (mark s i j) t := by
  obtain ⟨u,scan,out⟩ := accept TopBatch.signer_batch TopCall.signer h first (aligned v)
  have next := Signer.Entry.selected (t := u) out.pc (by rw [out.flag]; decide)
  obtain ⟨t,k,c,le,bound,run,done,saved,counted⟩ := (out.chosen v w).run_counts
  rw [out.source] at saved
  exact ⟨t,_,_,by omega,by omega,(scan.trans next).trans run,done,
    fun x lo hi => saved_of_mem (t := u.setPC 0x1018) out.mem (saved x lo hi),counted⟩

/-- From root combine through the seed call to the first live scan.
Only the seed consumes a hash block after the batch has reached root. -/
theorem live (h : Ready s 0x5808 0x1010 m n) (first : First (prepared s) m n i j)
    (v : Readable s i j) (w : Workspace (initialState legacy2752 .sign input) s) (hash : Hash) :
    let z := initialState legacy2752 .sign input
    ∃ t k c, k ≤ successCost n i j + 55508 ∧ c ≤ successCost n i j + 55655 ∧
      Signer.Scan.Live z hash (mark s i j) (Signer.Scan.savedHistory z hash)
        (2^25) 26 ([],fun _ => 0) t ∧
      ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel+k) s) =
        (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge c 1 := by
  obtain ⟨u,scan,out⟩ := accept TopBatch.signer_batch TopCall.signer h first (aligned v)
  have next := Signer.Entry.selected (t := u) out.pc (by rw [out.flag]; decide)
  obtain ⟨t,k,c,le,bound,live,exec⟩ := (out.chosen v w).execute hash
  refine ⟨t,k+(successCost n i j+1),successCost n i j+1+c,by omega,by omega,live,fun fuel => ?_⟩
  rw [← Nat.add_assoc,(scan.trans next).execute,evalWithAnswerFn_map,exec,charge_charge]

#print axioms Copied.tokens
#print axioms counts
#print axioms live
end Alias29.U2752.HT3.Root
