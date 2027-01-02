import Alias29TreeInvariant
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 4200
set_option maxHeartbeats 190000

variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}

theorem Inv.place (h : Inv m sk s t i xs) (hi : i < 412) (r : Regs m (i+1) u)
    {v : Value} (out : stored u i v) (mem : MemEqOutside [(address i,address i+32)] t u) :
    Inv m sk s u (i+1) (xs++[v]) ∧ CoeffSame t u := by
  have b := range hi
  have f : Fixed m t u := by
    intro a ha
    apply preservation mem
    unfold fixedRange at ha
    unfold address
    have g := m.feasible.2.1
    omega
  refine ⟨⟨r,f.keepStatic h.data,?_,(f _ (by cases m <;> unfold fixedRange <;> decide)).trans h.ret,
    (f _ (by cases m <;> unfold fixedRange <;> decide)).trans h.profile,
      by rw [List.length_append,h.len];rfl,hi,?_⟩,?_⟩
  · intro e x hx
    exact (f x (by subst m;unfold fixedRange;change _ ∨ _ ∨ _ ∨ 16736144 ≤ x.toNat;omega)).trans (h.signed e x hx)
  · intro j hj
    by_cases q : j < xs.length
    · rw [List.getElem_append_left q]
      have ji : j < i := by rw [←h.len];exact q
      have bj := range (ji.trans hi)
      have neq : slot j ≠ slot i := fun e => (Nat.ne_of_lt ji) (distinct (ji.trans hi) hi e)
      have c := h.leaves j q
      unfold stored at *
      refine ⟨(preservation mem _ ?_).trans c.1,(preservation mem _ ?_).trans c.2.1,
        (preservation mem _ ?_).trans c.2.2⟩ <;> unfold address <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega
    · have eq : j = xs.length := by simp only [List.length_append,List.length_singleton] at hj;omega
      subst j
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self,List.getElem_cons_zero]
      rw [h.len]
      exact out
  · intro a ha hb
    apply preservation mem
    unfold address;omega

def value (s : MachineState) : Value := (s.getReg .x10,s.getReg .x11,s.getReg .x12)
def nextPC (m : Mode) (j : Nat) := if j < 412 then pos m 20 else pos m 70
theorem place (h : Inv m sk s t i xs) (hi : i < 412) (pc : t.pc = pos m 51) :
    ∃ u, Steps m.image t 26 26 u ∧ u.pc = nextPC m (i+1) ∧
      Inv m sk s u (i+1) (xs++[value t]) ∧ CoeffSame t u ∧ u.getReg .x23 = t.getReg .x23 := by
  obtain ⟨_,_,_,a,b,c,_⟩ := m.feasible
  obtain ⟨t1,k1,p1,r1,m1,ii,dd,x,y,z⟩ := trR_spec m t pc h.regs (topRow h.data.metadata) a c
  have k2 := jump56 (m:=m) (s:=t1) p1
  let t2 := callSite m 56 m.leaf_pos t1
  obtain ⟨t3,k3,i3,d3,p3,r3,m3⟩ := leafPos_spec (leafPosAt m) t2 rfl 3 i (by decide) hi ii dd
  replace p3 : t3.pc = pos m 57 := p3.trans (by change pos m 57 &&& ~~~1#64 = _;cases m <;> decide)
  have eq : ∀ a, t3.getMem a = t.getMem a := fun a => (m3 a (by simp)).trans (m1 a)
  have r := h.regs.keep r1 (by decide)
  have r' : Regs m i t2 := ⟨r.r2,r.r8,r.r9,r.r18,r.r19,r.r20,r.r21,r.r22⟩
  have h3 := h.move (r'.keep r3 (by decide)) (fun a _ => eq a) (fun a _ _ => eq a)
  have sh : shallow 3 i ≤ htHeight 3 := by unfold shallow;split <;> decide
  obtain ⟨t4,k4,p4,r4,m4,inc,hx,hy,hz⟩ := trS_spec m t3 p3 h3.regs (topRow h3.data.metadata)
    a b c (by decide) (by decide) (lt_trans (range hi).2 (by decide)) (by decide) sh (by omega) (by decide) i3 d3
  have regs : Regs m (i+1) t4 :=
    ⟨(r4 _ (by decide)).trans h3.regs.r2,(r4 _ (by decide)).trans h3.regs.r8,
      (r4 _ (by decide)).trans h3.regs.r9,(r4 _ (by decide)).trans h3.regs.r18,
      (r4 _ (by decide)).trans h3.regs.r19,(r4 _ (by decide)).trans h3.regs.r20,
      (r4 _ (by decide)).trans h3.regs.r21,inc⟩
  have out : stored t4 i (value t) :=
    ⟨hx.trans ((r3 _ (by decide)).trans x),hy.trans ((r3 _ (by decide)).trans y),
      hz.trans ((r3 _ (by decide)).trans z)⟩
  obtain ⟨inv,cc⟩ := h3.place hi regs out m4
  refine ⟨_,((k1.trans k2).trans k3).trans k4,?_,inv,
    fun a ha hb => (cc a ha hb).trans (eq a),(r4 _ (by decide)).trans ((r3 _ (by decide)).trans (r1 .x23 (by decide)))⟩
  rw [p4,nextPC]
  change m.base + (if i+1 < 412 then 0x50#64 else 0x118#64) = _
  split <;> rfl
#print axioms place
end Alias29.Images.Tree
