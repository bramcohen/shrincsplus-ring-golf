import Alias29RingConfig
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

namespace Batch
def actualGuard (j : Nat) (x q : Word) := if j = 45 then guardW 45 x q else 0#64
theorem configAll {s : MachineState} {j : Nat} {x q : Word} (hj : j < 46) (hp : s.pc = pc 70)
    (u : s.getReg .x8 = addr j) (v : s.getReg .x9 = BitVec.ofNat 64 j) (d : s.getMem (addr j) = x)
    (w : s.getReg .x10 = 4096#64) (r : s.getMem 5160#64 = q) :
    ∃ t k, Steps Sign.image s k k t ∧ k ≤ 21 ∧ t.pc = pc 91 ∧
      t.getReg .x22 = 0#64 ∧ t.getReg .x24 = capW x ∧ t.getReg .x27 = baseW j ∧
      t.getReg .x29 = wantW j x ∧ t.getReg .x31 = actualGuard j x q ∧ RegsPreserved cfg s t ∧ t.mem = s.mem := by
  obtain ⟨a,e,p,i,c,b,y,g,f,m⟩ := mainSetup hj hp u v d
  by_cases z : j=45
  · subst j
    obtain ⟨t,l,p',h,k,n⟩ := guardSetup p ((f _ (by decide)).trans u) ((f _ (by decide)).trans w) b
      (x:=x) (q:=q) (by rw [MachineState.getMem,m];exact d) (by rw [MachineState.getMem,m];exact r)
    refine ⟨_,_,e.trans l,by decide,p',(k _ (by decide)).trans i,(k _ (by decide)).trans c,
      (k _ (by decide)).trans b,(k _ (by decide)).trans y,h,?_,n.trans m⟩
    intro z hz
    exact (k z (by simp only [cfg,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢;tauto)).trans (f z hz)
  · rw [if_neg z] at p
    exact ⟨_,_,e,by decide,p,i,c,b,y,by rw [actualGuard,if_neg z,g],f,m⟩

structure Before (p : Batch) (h : Nat) (s : MachineState) : Prop where
  pos : s.pc = pc 63
  height : Height h
  num : s.getMem 4376#64 = BitVec.ofNat 64 h
  width : p.width = Ring.width h p.layer
  port : Port s p.hdr
  rad : s.getReg .x3 = 131#64
  slot : s.getReg .x30 = BitVec.ofNat 64 p.slot
  index : s.getReg .x9 = BitVec.ofNat 64 p.layer
  ptr : s.getReg .x8 = addr p.layer
  lim : s.getReg .x23 = 2049#64
  dst : s.getReg .x20 = BitVec.ofNat 64 p.dst
  src : s.getReg .x19 = BitVec.ofNat 64 p.src
  read : Readable p s
  want : p.want = wantW p.layer (s.getMem (addr p.layer))
  guard : p.guard = actualGuard p.layer (s.getMem (addr p.layer)) (s.getMem 5160#64)
  cap : p.guard = 0#64 → capW (s.getMem (addr p.layer)) = BitVec.ofNat 64 (256*p.cap)

theorem Readable.keep {p : Batch} {s t : MachineState} (h : Readable p s) (e : t.mem = s.mem) : Readable p t := by
  refine ⟨?_,?_⟩
  · intro g;unfold SkSeedInMem MachineState.getMem;rw [e];exact h.seed g
  · intro z i l j d
    obtain ⟨a,b⟩ := h.pairs z i l j d
    exact ⟨a,moveHere b e⟩

def enterClob := Reg.x21 :: cfg
theorem enter {s : MachineState} {p : Batch} {h : Nat} (f : Before p h s) :
    ∃ u j, Steps Sign.image s j j u ∧ j ≤ 28 ∧ LoopAt p 0 u ∧ RegsPreserved enterClob s u ∧ u.mem = s.mem := by
  obtain ⟨t,k,r,kb,q,w,g,m⟩ := count s f.height p.hl f.pos f.port.src f.index f.lim f.num
  obtain ⟨u,l,o,lb,z,i,c,b,y,a,v,n⟩ := configAll p.hl q ((g _ (by decide)).trans f.ptr) ((g _ (by decide)).trans f.index)
    (x:=s.getMem (addr p.layer)) (by rw [MachineState.getMem,m];rfl) ((g _ (by decide)).trans f.port.src)
    (q:=s.getMem 5160#64) (by rw [MachineState.getMem,m];rfl)
  have e : RegsPreserved enterClob s u := by
    intro r hr
    simp only [enterClob,cfg,List.mem_cons,List.not_mem_nil,or_false] at hr
    exact (v r (by simp only [cfg,List.mem_cons,List.not_mem_nil,or_false];tauto)).trans
      (g r (by simp;tauto))
  have mu := n.trans m
  have l0 : 0 < p.width := f.width.symm ▸ widthPos h p.layer
  refine ⟨_,_,r.trans o,by omega,⟨z.trans (if_pos l0).symm,?_,(e _ (by decide)).trans f.rad,
    y.trans f.want.symm,(e _ (by decide)).trans f.slot,a.trans f.guard.symm,i,(e _ (by decide)).trans f.lim,
    ?_,?_,?_,(e _ (by decide)).trans f.src,fun h => c.trans (f.cap h),f.read.keep mu⟩,e,mu⟩
  · obtain ⟨op,src,len,dst,v0,v1⟩ := f.port
    exact ⟨(e _ (by decide)).trans op,(e _ (by decide)).trans src,(e _ (by decide)).trans len,
      (e _ (by decide)).trans dst,by rw [MachineState.getMem,mu];exact v0,by rw [MachineState.getMem,mu];exact v1⟩
  · rw [b,baseW,base,Tree.shl_ofNat,BitVec.add_comm,BitVec.ofNat_add (x:=256)]
  · rw [v _ (by decide),w,f.width]
  · rw [e _ (by decide),f.dst,out,Nat.zero_mul,Nat.add_zero]
#print axioms enter
end Batch
end Alias29.Images.Ring
