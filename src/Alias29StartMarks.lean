import Alias29StartStrip
import Alias29StartDispatch
/- The two startup divmod calls, adapted from Match/Machine/SignTopInit. -/
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 7500
set_option maxHeartbeats 330000
set_option linter.unusedSimpArgs false

def raw (n : Node) := n.toNat / 2^19
def mark (n : Node) : Fin 108098 := ⟨raw n / 5 % 108098,Nat.mod_lt _ (by decide)⟩
def remCode (n : Node) := raw n / 5 / 108098
def pairAt (s : MachineState) (x y : Node) :=
  s.getMem 327744 = nodeLo0 x ∧ s.getMem 327752 = nodeLo1 x ∧
  s.getMem 327776 = nodeLo0 y ∧ s.getMem 327784 = nodeLo1 y
def marked (s : MachineState) (x y : Node) :=
  s.getMem 4992 = BitVec.ofNat 64 (mark x).val ∧ s.getMem 5000 = BitVec.ofNat 64 (mark y).val ∧
  s.getMem 5008 = BitVec.ofNat 64 (remCode x) ∧ s.getMem 5016 = BitVec.ofNat 64 (remCode x / 2^64) ∧
  s.getMem 5024 = BitVec.ofNat 64 (remCode y) ∧ s.getMem 5032 = BitVec.ofNat 64 (remCode y / 2^64)
def dpCall (s : MachineState) (ret addr w v : Word) :=
  s.pc = Sign.PC_CODE_build_dp0_only ∧ s.getReg .x1 = ret ∧ s.getReg .x10 = addr ∧
  s.getReg .x11 = 11 ∧ s.getReg .x12 = w ∧ s.getReg .x13 = v

theorem rawBound (x : Node) : raw x < 2^128 := lt_of_le_of_lt (Nat.div_le_self ..) x.isLt

theorem twoMarks {s : MachineState} {x y : Node} (hp : s.pc = 4140#64)
    (hr : At s 16736256 signData) (h : pairAt s x y) :
    ∃ t k cyc, k ≤ 1343 ∧ cyc ≤ 1367 ∧ Steps Sign.image s k cyc t ∧
      dpCall t 4272 65536 43 396 ∧ t.getReg .x2 = s.getReg .x2 ∧ marked t x y ∧
      ∀ a : Word, a.toNat < 4992 ∨ 5040 ≤ a.toNat → t.getMem a = s.getMem a := by
  obtain ⟨xl,xh,yl,yh⟩ := h
  have s1 := run11 s hp True.intro
  have hH : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := Hot.roWord (roAt hr) 6 (by decide)
  have g0 : (st11 s).getReg .x10 = BitVec.ofNat 64 (raw x) := by
    change s.getMem 327744 >>> 19 ||| s.getMem 327752 <<< 45 = _
    rw [xl,xh]; exact (shr19 (nd:=x)).1
  have g1' : (st11 s).getReg .x11 = BitVec.ofNat 64 (raw x / 2^64) := by
    change s.getMem 327752 >>> 19 = _
    rw [xh]; exact (shr19 (nd:=x)).2
  obtain ⟨u1,k1,y1,hk1,hy1,g1,p1,a1,a2,a3,r1,m1⟩ :=
    strip_run (st11 s) rfl (rawBound x) g0 g1' hH
  have x18 : u1.getReg .x18 = BitVec.ofNat 64 HMSG_T := (r1 _ (by decide)).trans hH
  have x19 : u1.getReg .x19 = 4992#64 := r1 _ (by decide)
  have x8 : u1.getReg .x8 = 327680#64 := r1 _ (by decide)
  have x2 : u1.getReg .x2 = s.getReg .x2 := r1 _ (by decide)
  replace m1 : ∀ a, u1.getMem a = s.getMem a := m1
  replace p1 : u1.pc = 4196#64 := p1.trans (by change 4196#64 &&& ~~~1#64 = _; decide)
  generalize st11 s = v1 at *
  have s2 := run25 u1 p1 (by
    simp only [Result.obligs,b25.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,x19,x8];decide)
  have m2 : ∀ a, (st25 u1).getMem a = if a = u1.getReg .x19 + 24#64 then u1.getReg .x11 else
      if a = u1.getReg .x19 + 16#64 then u1.getReg .x10 else
      if a = u1.getReg .x19 + 0#64 then u1.getReg .x12 else u1.getMem a := fun a => rfl
  rw [x19] at m2
  have c0 : (st25 u1).getReg .x10 = BitVec.ofNat 64 (raw y) := by
    change u1.getMem (u1.getReg .x8 + 96#64) >>> 19 ||| u1.getMem (u1.getReg .x8 + 104#64) <<< 45 = _
    rw [x8,m1,m1,show s.getMem (327680#64 + 96#64) = _ from yl,show s.getMem (327680#64 + 104#64) = _ from yh]
    exact (shr19 (nd:=y)).1
  have c1 : (st25 u1).getReg .x11 = BitVec.ofNat 64 (raw y / 2^64) := by
    change u1.getMem (u1.getReg .x8 + 104#64) >>> 19 = _
    rw [x8,m1,show s.getMem (327680#64 + 104#64) = _ from yh]
    exact (shr19 (nd:=y)).2
  obtain ⟨u3,k3,y3,hk3,hy3,g3,p3,d1,d2,d3,r3,m3⟩ :=
    strip_run (st25 u1) rfl (rawBound y) c0 c1 x18
  have z19 : u3.getReg .x19 = 4992#64 := (r3 _ (by decide)).trans x19
  have z2 : u3.getReg .x2 = s.getReg .x2 := (r3 _ (by decide)).trans x2
  replace p3 : u3.pc = 4240#64 := p3.trans (by change 4240#64 &&& ~~~1#64 = _; decide)
  generalize st25 u1 = v3 at *
  have s4 := run36 u3 p3 (by
    simp only [Result.obligs,b36.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,z19];decide)
  have m4 : ∀ a, (st36 u3).getMem a = if a = u3.getReg .x19 + 40#64 then u3.getReg .x11 else
      if a = u3.getReg .x19 + 32#64 then u3.getReg .x10 else
      if a = u3.getReg .x19 + 8#64 then u3.getReg .x12 else u3.getMem a := fun a => rfl
  rw [z19] at m4
  refine ⟨_,_,_,?_,?_,(((s1.trans g1).trans s2).trans g3).trans s4,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,z2,?_,?_⟩
  · omega
  · omega
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rw [m4]
    · exact (m3 _).trans ((m2 _).trans a3)
    · exact d3
    · exact (m3 _).trans ((m2 _).trans a1)
    · exact (m3 _).trans ((m2 _).trans a2)
    · exact d1
    · exact d2
  · intro a ha
    rw [m4,if_neg (by rintro rfl;revert ha;decide),if_neg (by rintro rfl;revert ha;decide),
      if_neg (by rintro rfl;revert ha;decide),m3,m2,if_neg (by rintro rfl;revert ha;decide),
      if_neg (by rintro rfl;revert ha;decide),if_neg (by rintro rfl;revert ha;decide),m1]

#print axioms twoMarks
end Alias29.Images.Startup
