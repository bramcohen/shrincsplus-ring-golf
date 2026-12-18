import Alias29RingPrime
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

variable {s t : MachineState} {p : Info} {i : Nat} {b : Begin}

theorem moveHere {base j : Nat} {x : Node} (a : Here s base j x) (m : t.mem = s.mem) :
    Here t base j x := by
  simp only [Here,AtNode,NodeAt,MachineState.getMem,m]
  exact a
theorem startBody (h : Prime p s i) (d : Supply p s i b) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 20 ∧ Launch p t b ∧ RegsPreserved siteClob s t ∧ t.mem = s.mem := by
  have e := run 91 3 selectBody (by decide) s h.pos trivial
  let a := selectBody.res.toState s
  have c : a.pc = if s.getReg .x31 == 0#64 then pc 119 else pc 94 := rfl
  rw [h.g] at c
  have j : RegsPreserved [.x4] s a := SymState.regsPreserved rfl _ _
  have base : a.getReg .x4 = BitVec.ofNat 64 p.base := h.init
  cases b with
  | seed x =>
    obtain ⟨w,u,ss,rfl⟩ := d
    rw [if_neg (by simpa using w)] at c
    have aa : SkSeedInMem a u := ⟨ss.1,ss.2⟩
    obtain ⟨z,k,hp,v,sv,r,m⟩ := getSeedInput c aa
    have rr : RegsPreserved siteClob s z := by
      intro q hq
      simp only [siteClob,List.mem_cons] at hq
      exact (r q (fun b => hq (.inr b))).trans (j q (by simp;tauto))
    refine ⟨_,_,e.trans k,by decide,prepared h rr m ((r _ (by decide)).trans base) ⟨hp,v⟩ le_rfl ?_,rr,m⟩
    rw [sv,r .x4 (by decide)];rfl
  | pair x y n =>
    obtain ⟨w,nl,h24,buf,u,f,g⟩ := d
    rw [w,if_pos (by decide)] at c
    obtain ⟨v,l,z,le,hp,lx,ly,m,mem⟩ := childPair a c h.lim h.size h.index
    have vr : RegsPreserved [.x4,.x6,.x7] s v := by
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      exact (m q (by simp [tmp];tauto)).trans (j q (by simp;tauto))
    have vv : v.mem = s.mem := mem
    obtain ⟨t,tv,q,ax,ay,sr,r,mt⟩ := getChildren hp ((vr _ (by decide)).trans u) lx ly (moveHere f vv) (moveHere g vv)
    have rr : RegsPreserved siteClob s t := by
      intro q hq
      simp only [siteClob,loadClob,List.mem_cons,List.not_mem_nil,or_false] at hq
      exact (r q (by simp only [loadClob,List.mem_cons,List.not_mem_nil,or_false];tauto)).trans (vr q (by simp;tauto))
    have bt := (r .x4 (by decide)).trans ((m _ (by decide)).trans base)
    refine ⟨_,_,(e.trans z).trans tv,?_,prepared h rr (mt.trans vv) bt ⟨q,ax,ay,(rr _ (by decide)).trans h.r⟩ nl ?_,rr,mt.trans vv⟩
    · change 3+l+11 ≤ 20;omega
    · rw [sr,r .x4 (by decide),vr .x24 (by decide),h24];rfl
#print axioms startBody
end Alias29.Images.Ring
