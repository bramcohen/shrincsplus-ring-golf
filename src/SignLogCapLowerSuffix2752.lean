import SignLogCapLowerBank2752
import SignLogHeadTail2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeads.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Append (Bank Chain pointer)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

structure Suffix (s : MachineState) (live : Word → Prop) (xs : List Word)
    (d : Word) : Prop where
  chain : Chain s (selected s) xs d
  used : ∀ x ∈ xs, live x

structure Held (s : MachineState) (live : Word → Prop) (xs : List Word)
    (d : Word) : Prop extends Suffix s live xs d where
  nz : saved s ≠ 0
  fromLink : ∃ x, live x ∧ saved s = x+28

variable {s t : MachineState} {d p : Word} {live : Word → Prop} {xs : List Word}
    {head ends : Fin 128 → Word} {ps : Fin 128 → List Word}

theorem start (a : Bank s head live ps ends) (k : Fin 128)
    (zero : saved s = 0) (slot : firstSlot s = head k) :
    Suffix s live (ps k) (ends k) := by
  refine ⟨?_,a.used k⟩
  rw [selected,if_pos zero,slot]
  exact a.chain k

theorem Held.frame (a : Held s live xs d) (cursor : saved t = saved s)
    (links : ∀ x, live x → pointer t (x+28) = pointer s (x+28)) :
    Held t live xs d := by
  obtain ⟨x,hx,eq⟩ := a.fromLink
  refine ⟨⟨?_,a.used⟩,cursor ▸ a.nz,x,hx,cursor.trans eq⟩
  have same : selected t = selected s := by
    rw [selected,selected,cursor,if_neg a.nz,if_neg a.nz]
  rw [same]
  apply a.chain.transport _ (fun y hy => links y (a.used y hy))
  rw [selected,if_neg a.nz,eq]
  exact links x hx

theorem Suffix.step (a : Suffix s live xs d) (ready : Ready s)
    (apart : ∀ x, live x → cur s ≠ x+28)
    (fits : ∀ x, live x → ((x+28).truncate 32).zeroExtend 64 = x+28)
    (nz : ∀ x, live x → x+28 ≠ 0) :
    ∃ t n, Steps SignerLog.image s n n t ∧ n ≤ 13 ∧ Result s t ∧
      ((xs = [] ∧ t.pc = (s.getReg .x1 + 48) &&& ~~~1#64 ∧ t.mem = s.mem) ∨
       (∃ x ys, xs = x::ys ∧ live x ∧
         t.pc = (s.getReg .x1 + 20) &&& ~~~1#64 ∧ t.getReg .x16 = x+32 ∧
         t.mem = (s.setWord32 (cur s) ((x+28).truncate 32)).mem ∧
         saved t = x+28 ∧ Held t live ys d)) := by
  obtain ⟨t,n,run,cost,out⟩ := scan scanSite ready a.chain
  refine ⟨t,n,run,cost,out,?_⟩
  cases xs with
  | nil => exact Or.inl ⟨rfl,exhausted a.chain out⟩
  | cons x ys =>
    obtain ⟨pc,reg,mem,_⟩ := found a.chain out
    have hx := a.used x (List.mem_cons_self ..)
    obtain ⟨link,_,chain⟩ := tail ready a.chain out
      (fun y hy => apart y (a.used y hy)) (fits x hx) (nz x hx)
    refine Or.inr ⟨x,ys,rfl,hx,pc,reg,mem,link,⟨chain,?_⟩,?_,x,hx,link⟩
    · exact fun y hy => a.used y (List.mem_cons_of_mem _ hy)
    · rw [link]
      exact nz x hx

#print axioms start
#print axioms Held.frame
#print axioms Suffix.step
end Alias29.U2752.LogHeads.Scan
