import Alias29RingPlan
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

namespace Plan
structure Cursor (p : Plan) (j : Nat) (d : Nat → Node) (s : MachineState) : Prop where
  posPC : s.pc = pc 63
  layer : j < 46
  port : Port s p.hdr
  rad : s.getReg .x3 = 131#64
  lim : s.getReg .x23 = 2049#64
  tab : s.getReg .x8 = addr j
  idx : s.getReg .x9 = BitVec.ofNat 64 j
  src : s.getReg .x19 = BitVec.ofNat 64 (buffer (j+1))
  dst : s.getReg .x20 = BitVec.ofNat 64 (buffer j)
  slot : s.getReg .x30 = BitVec.ofNat 64 (pos j)
  read : (p.stage j d).Readable s
  book : p.Book s

variable {p : Plan} {j k n : Nat} {d : Nat → Node} {s t : MachineState} {z : Batch.Values}
theorem before (h : p.Cursor j d s) : Batch.Before (p.stage j d) p.h s := by
  have e := normLayer h.layer
  refine ⟨h.posPC,p.ok,h.book.1,rfl,h.port,h.rad,?_,?_,?_,h.lim,h.dst,h.src,h.read,?_,?_,?_⟩
  · change _ = BitVec.ofNat 64 (pos (layer j));rw [e,h.slot]
  · change _ = BitVec.ofNat 64 (layer j);rw [e,h.idx]
  · change _ = addr (layer j);rw [e,h.tab]
  · rw [h.book.2.2 _ (p.stage j d).hl];rfl
  · rw [h.book.2.2 _ (p.stage j d).hl,h.book.2.1];rfl
  · intro g
    have j45 : j ≠ 45 := by rintro rfl;exact guardNe g
    have l : j < 45 := by have := h.layer;omega
    change capW (s.getMem (addr (layer j))) = BitVec.ofNat 64 (256*cap (layer j))
    rw [e,h.book.2.2 j h.layer,p.caps j l]

theorem bookMove (h : p.Book s) (e : Batch.Complete (p.stage j d) s t z k n) : p.Book t := by
  have r (a : Word) (ha : 4192 ≤ a.toNat ∧ a.toNat < 8192) :=
    e.outside a (.inr (.inl ha)) endBound
  refine ⟨(r _ (by decide)).trans h.1,(r _ (by decide)).trans h.2.1,?_⟩
  intro i hi
  exact (r _ (by rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).trans (h.2.2 i hi)
theorem child {i r h : Nat} (l : i < width h j)
    (a : r = 2*i%2049 ∨ r = (2*i+1)%2049) : r < width h (j+1) := by
  rw [width_step]
  rcases a with rfl|rfl <;> apply lt_min <;> omega

theorem available (a : j+1 < 46) (e : Batch.Complete (p.stage (j+1) d) s t z k n) :
    (p.stage j z.data).Readable t := by
  have l : j < 45 := by omega
  refine ⟨fun h => False.elim (h (guardEq l)),?_⟩
  intro _ i hi r hr
  change i < width p.h (layer j) at hi
  rw [normLayer (by omega)] at hi
  have h := child hi hr
  have u := h.trans_le (widthMax _ _)
  refine ⟨?_,e.here (show r < width p.h (layer (j+1)) by rw [normLayer a];exact h)⟩
  change 65536 ≤ buffer (j+1)+r*32 ∧ (buffer (j+1)+r*32+24 ≤ buffer j ∨
    buffer j+width p.h (layer j)*32 ≤ buffer (j+1)+r*32)
  have := separated j
  have := (bufferBound (j+1)).1
  have := widthMax p.h (layer j)
  omega

theorem lower (h : p.Cursor (j+1) d s) (e : Batch.Complete (p.stage (j+1) d) s t z k n) :
    p.Cursor j z.data t := by
  have a := h.layer
  obtain ⟨q,u,v,b,c,i,r,l,f,_⟩ := e.facts
  have m : (p.stage (j+1) d).layer = j+1 := normLayer a
  rw [m,if_neg (by omega)] at q
  rw [m] at b c i
  refine ⟨q,by omega,f,r,l,?_,?_,u,?_,?_,available a e,bookMove h.book e⟩
  · rw [c,addr,show 5176+8*(j+1)=5184+8*j by omega]
  · rw [i,Pre.ofNat_dec (by omega)]
  · change t.getReg .x20 = BitVec.ofNat 64 (buffer (j+2)) at v
    rw [bufferStep] at v;exact v
  · rw [b,pos,show 8192+32*(j+1)=8224+32*j by omega]
#print axioms lower
end Plan
end Alias29.Images.Ring
