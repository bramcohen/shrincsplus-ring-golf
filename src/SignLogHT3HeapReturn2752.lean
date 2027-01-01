import SignLogHT3HeapOffer2752
import SignSelectedSetup
import Top2752Narrow
import Uniform2752AskedReads

/-! See SignLogHT3HeapReturnFrame2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Signer.Scan (Chosen chosenPair)
open Signer.TopTokens (mark)
open Uniform2752.Asked (calls calls_bind calls_pure)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000

def Front (E L : MachineState) :=
  ∀ a : Word, a.toNat < 0x2000 ∨ (0x6210 ≤ a.toNat ∧ a.toNat < 0x80000) ∨
    0xff6000 ≤ a.toNat → L.getMem a = E.getMem a

variable {E L t : MachineState} {p : Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node}
  {sk : SecretKey} {h : Hash}

theorem Front.trans (a : Front E L) (b : HT3.Launch.CallerFrame L t) : Front E t := by
  intro q hq
  exact (b q (by unfold HT3.Launch.CallerAddr; omega)).trans (a q hq)

theorem Front.startup (a : Front E t) (q : Word)
    (hq : Signer.Scan.StartupWord q ∨ (0x10000 ≤ q.toNat ∧ q.toNat < 0x40000)) :
    t.getMem q = E.getMem q := by
  apply a
  rcases hq with (listed|hist|high)|count
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · unfold Signer.Scan.Bitmap.Region at hist; omega
  · exact .inr (.inr high)
  · omega

noncomputable def inputLeaves (h : Hash) (sk : SecretKey) := triples (evalWithAnswerFn h (leaves sk))

theorem calls_root (h : Hash) (sk : SecretKey) :
    calls h (root scanFull sk) =
      calls h (leaves sk) ++ calls h (fullPass (inputLeaves h sk)) := by
  rw [root,calls_bind]
  simp only [map_eq_bind_pure_comp,calls_bind,Function.comp_apply,calls_pure,List.append_nil]
  rfl

theorem answer_root (ok : evalWithAnswerFn h (root scanFull sk) = some p) :
    ∃ a, evalWithAnswerFn h (fullPass (inputLeaves h sk)) = some a ∧ scanFull.pair a = p := by
  rw [root,evalWithAnswerFn_bind,evalWithAnswerFn_map] at ok
  change Option.map (fun a : Tree × Tree => (a.1.val,a.2.val)) (evalWithAnswerFn h (fullPass (inputLeaves h sk))) = some p at ok
  cases e : evalWithAnswerFn h (fullPass (inputLeaves h sk)) with
  | none => rw [e] at ok; contradiction
  | some a => rw [e] at ok; exact ⟨a,rfl,Option.some.inj ok⟩

theorem Exit.success (out : Exit L t (evalWithAnswerFn h (fullPass (inputLeaves h sk))))
    (front : Front E L) (ok : evalWithAnswerFn h (root scanFull sk) = some p) :
    t.getReg .x10 ≠ 0 ∧ chosenPair t = p ∧ Chosen E (mark p) t ∧ Front E t := by
  obtain ⟨a,answer,pair⟩ := answer_root ok
  obtain ⟨hit,read,valid⟩ := out.hit a answer
  rw [pair] at read
  have eq : chosenPair t = p := by
    change ((TopCall.pair t).1.setWidth 129,(TopCall.pair t).2.setWidth 129) = p
    rw [read]
    exact root_narrow h sk ok
  have kept := front.trans out.kept.caller
  exact ⟨hit,eq,⟨out.kept.stack,valid,congrArg mark eq,kept.startup⟩,kept⟩

#print axioms Front.trans
#print axioms Front.startup
#print axioms calls_root
#print axioms answer_root
#print axioms Exit.success
end Alias29.U2752.Top.Mem.SignerHeap
