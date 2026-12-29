import SignLogHT3RecordJoin2752

/-! See docs/reduction/SignLogHT3RecordSuccess2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open HT3
open SignerLog (sub)
open SignerLog.Log (LOG)
open Signer.Scan (Chosen chosenPair)
open Signer.TopTokens (mark child)
open Alias29.Images.FieldTree (Node)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

structure Success (entry t : MachineState) (p : Node × Node) : Prop where
  pc : t.pc = 0x1010
  hit : t.getReg .x10 ≠ 0
  chosen : Chosen entry (mark p) t
  pair : chosenPair t = p
  log : t.getMem LOG = 0
  words : ∀ q : Word, q = 16 ∨ q = 24 → t.getMem q = entry.getMem q
  span : ∀ q : Word, 0x70010 ≤ q.toNat → q.toNat < 0x710e0 → t.getMem q = entry.getMem q

def decoded (t : MachineState) : Node × Node :=
  (child (t.getReg .x12) (t.getReg .x13),child (t.getReg .x15) (t.getReg .x16))

variable {s t : MachineState} {x : ShrincsGolf.Input sub.sizes .sign}
  {m n i j : Nat} {p : Node × Node}

private theorem limb_child (s : MachineState) (r : Reg) :
    child (Alias29.Images.Startup.nodeLo0 (TopCall.node s r))
      (Alias29.Images.Startup.nodeLo1 (TopCall.node s r)) =
      child (s.getMem (s.getReg r)) (s.getMem (s.getReg r + 8)) := by
  unfold Alias29.Images.Startup.nodeLo0 Alias29.Images.Startup.nodeLo1 TopCall.node
  rw [BitVec.extractLsb'_append_eq_right,BitVec.extractLsb'_append_eq_of_le (by decide),
    BitVec.extractLsb'_eq_self]

theorem accepted_pair (out : Root.Accepted s t 0x1010 m n i j) :
    chosenPair t = decoded t := by
  rw [decoded,out.limbs.lo0,out.limbs.hi0,out.limbs.lo1,out.limbs.hi1]
  unfold TopCall.pair
  simp only [limb_child,chosenPair,out.x17,out.x18,MachineState.getMem,out.mem]
  rfl

theorem decoded_eq (l : p.1.toNat < 2^128) (r : p.2.toNat < 2^128)
    (a : t.getReg .x12 = Alias29.Images.FieldTree.nodeLo0 p.1)
    (b : t.getReg .x13 = Alias29.Images.FieldTree.nodeLo1 p.1)
    (c : t.getReg .x15 = Alias29.Images.FieldTree.nodeLo0 p.2)
    (d : t.getReg .x16 = Alias29.Images.FieldTree.nodeLo1 p.2) : decoded t = p := by
  rw [decoded,a,b,c,d,Signer.TopTokens.child_eq l,Signer.TopTokens.child_eq r]

theorem success (cert : FixedBatch.Checked.Certified (initialState sub .sign x) 0x1010 t)
    (hit : t.getReg .x10 ≠ 0) (pair : decoded t = p) :
    Success (initialState sub .sign x) t p := by
  obtain ⟨u,m,n,i,j,out,read,frame,stack⟩ := cert hit
  have post := LogCap.top_accept (x := x) out read ⟨stack,frame.startup⟩ frame
  obtain ⟨_,chosen,zero,words⟩ := post.hit hit
  have eq := (accepted_pair out).trans pair
  refine ⟨post.pc,hit,?_,eq,zero,words,?_⟩
  · rw [← eq,chosen.selected]
    exact chosen
  · intro q lo hi
    exact (congrFun out.mem q).trans (frame q (.inr (.inl ⟨by omega,by omega⟩)))

#print axioms accepted_pair
#print axioms decoded_eq
#print axioms success
end Alias29.U2752.SignerLog.HT3Return
