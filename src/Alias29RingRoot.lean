import Alias29RingConcrete
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open FieldTree.Sr
namespace Plan
variable {p : Plan} {j : Nat} {d : Nat → Node} {s t : MachineState} {z : Output}
theorem Trace.root (e : p.Trace j d s t z) :
    ∃ a x k n, Batch.Complete (p.stage 0 x) a t (z 0) k n := by
  induction e with
  | last e => exact ⟨_,_,_,_,e⟩
  | cons _ _ _ ih => simp only [replace,Nat.zero_ne_add_one,if_false];exact ih

def untouched := [Reg.x1,.x2,.x5,.x10,.x11,.x12]
theorem Trace.regs (e : p.Trace j d s t z) (r : Reg) (hr : r ∈ untouched) :
    t.getReg r = s.getReg r := by
  have rem {a b : MachineState} {q : Batch} {v k n} (h : Batch.Complete q a b v k n) :
      b.getReg r = a.getReg r := by
    obtain ⟨u,l,j,g,m,w,o⟩ := h.finish
    simp only [untouched,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (o.reg _ (by decide)).trans ((w.span.regs _ (by decide)).trans (g _ (by decide)))
  induction e with
  | last h => exact rem h
  | cons _ h _ ih => exact ih.trans (rem h)
theorem Trace.outside (e : p.Trace j d s t z) (a : Word)
    (h : a.toNat < 4096 ∨ 4192 ≤ a.toNat ∧ a.toNat < 8192 ∨
       9688 ≤ a.toNat ∧ a.toNat < 0xa8000 ∨ 0xc8040 ≤ a.toNat) :
    t.getMem a = s.getMem a := by
  have rem {s t : MachineState} {j : Nat} {d : Nat → Node} {z k n} (e : Batch.Complete (p.stage j d) s t z k n) :
      t.getMem a = s.getMem a := by
    apply e.frame
    have l : 0xa8000 ≤ (p.stage j d).dst := by change 0xa8000 ≤ buffer j;unfold buffer;split <;> decide
    have b := (p.stage j d).good.1
    have c := (p.stage j d).good.2.1
    have u : (p.stage j d).out (p.stage j d).width ≤ 0xc8040 := endBound
    simp only [slots,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  induction e with
  | last h => exact rem h
  | cons _ h _ ih => exact ih.trans (rem h)
theorem Trace.left (e : p.Trace j d s t z) :
    t.pc = pc 217 ∧ t.getReg .x19 = BitVec.ofNat 64 altBuf ∧
    t.getReg .x21 = BitVec.ofNat 64 (width p.h 0) ∧ Port t p.hdr ∧
    ∀ i, i < width p.h 0 → Here t altBuf i ((z 0).data i) := by
  obtain ⟨a,x,k,n,h⟩ := e.root
  obtain ⟨q,u,_,_,_,_,_,_,f,w⟩ := h.facts
  exact ⟨q,u,w,f,fun _ r => h.here r⟩
#print axioms Trace.left
end Plan

theorem rootWidth {h : Nat} (l : Height h) : width h 0 = 2*2^h ∧ tip0 h = 2^h ∧ 2^h ≤ 64 := by
  rcases (show h=4 ∨ h=5 ∨ h=6 by unfold Height at l;omega) with rfl|rfl|rfl <;> decide
def tops (h : Nat) (z : Plan.Output) : List (Node × Node) :=
  (List.range (2^h)).map (fun i => ((z 0).data (2*i),(z 0).data (2*i+1)))
def heap (h : Nat) := altBuf - 64*2^h
theorem heapReady {t : MachineState} {h : Nat} {z : Plan.Output}
    (l : Height h) (a : ∀ i, i < width h 0 → Here t altBuf i ((z 0).data i)) (pos : Nat)
    (i : Nat) (hi : tip0 h ≤ i) (u : i < 2*tip0 h) :
    NodeAt t (BitVec.ofNat 64 (heap h) + BitVec.ofNat 64 (64*i)) (msLv (ftsCtx pos (tops h z)) h i).1 ∧
    NodeAt t (BitVec.ofNat 64 (heap h) + BitVec.ofNat 64 (64*i+32)) (msLv (ftsCtx pos (tops h z)) h i).2 := by
  obtain ⟨e,v,w⟩ := rootWidth l
  rw [v] at hi u
  have logs : ∀ u : Fin 7, ∀ i : Fin 128, 2^u.val ≤ i.val → i.val < 2 * 2^u.val → Nat.log2 i.val = u.val := by decide +kernel
  have lg : Nat.log2 i = h := logs ⟨h,by unfold Height at l;omega⟩ ⟨i,by omega⟩ hi u
  have idx : i-2^h < 2^h := by omega
  have g : msLv (ftsCtx pos (tops h z)) h i =
      ((z 0).data (2*(i-2^h)),(z 0).data (2*(i-2^h)+1)) := by
    change (tops h z).getD (i-2^Nat.log2 i) 0 = _
    rw [lg]
    simp [tops,List.getD,idx]
  have m : heap h + 64*i = altBuf + (2*(i-2^h))*32 := by unfold heap altBuf;omega
  have n : heap h + (64*i+32) = altBuf + (2*(i-2^h)+1)*32 := by unfold heap altBuf;omega
  rw [g,←BitVec.ofNat_add,←BitVec.ofNat_add,m,n]
  exact ⟨(a _ (by omega)).2,(a _ (by omega)).2⟩
#print axioms heapReady
end Alias29.Images.Ring
