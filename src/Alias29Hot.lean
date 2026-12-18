import Alias29HotBound
import Alias29HotSpec
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 450000
set_option maxRecDepth 3000

def track (s : MachineState) :=
  (s.getReg .x1, s.getReg .x2, s.getReg .x3, s.getReg .x4, s.getReg .x8, s.getReg .x9,
   s.getReg .x13, s.getReg .x14, s.getReg .x15, s.getReg .x16, s.getReg .x17, s.getReg .x19,
   s.getReg .x20, s.getReg .x21, s.getReg .x22, s.getReg .x23, s.getReg .x24, s.getReg .x25,
   s.getReg .x26, s.getReg .x27)
def done (s t : MachineState) :=
  track t = track s ∧ t.mem = s.mem ∧
    ((t.pc = Sign.PC_hot_entry ∧ t.getReg .x18 = s.getReg .x18 + 1 ∧ t.getReg .x18 < t.getReg .x19) ∨
     (t.pc = Sign.PC_hot_live ∧ t.getReg .x18 = s.getReg .x18) ∨
     (t.pc = Sign.PC_hot_fail ∧ t.getReg .x18 = s.getReg .x18 + 1 ∧ t.getReg .x19 ≤ t.getReg .x18))
def Fast (s : MachineState) (n : Nat) (pick : Bool) :=
  ∃ k c t, Steps Sign.image s k c t ∧ k ≤ c ∧ c ≤ n ∧ done s t ∧ (t.pc = Sign.PC_hot_live ↔ pick = true)
theorem Fast.before {pick : Bool} {s t : MachineState} {k c n m : Nat}
    (h : Steps Sign.image s k c t) (hf : track t = track s) (hm : t.mem = s.mem)
    (hi : t.getReg .x18 = s.getReg .x18) (hk : k ≤ c) (hc : c+n ≤ m) (f : Fast t n pick) :
    Fast s m pick := by
  obtain ⟨l,d,u,g,hg,hd,hu,hv⟩ := f
  unfold done at hu
  rw [hf,hm,hi] at hu
  exact ⟨_,_,_,h.trans g, Nat.add_le_add hk hg, (Nat.add_le_add_left hd _).trans hc, hu,hv⟩
theorem Fast.live (s : MachineState) (h : s.pc = Sign.PC_hot_live) : Fast s 0 true :=
  ⟨_,_,_,Steps.refl _,by decide,by decide,⟨rfl,rfl,Or.inr (Or.inl ⟨h,rfl⟩)⟩,by simp [h]⟩

theorem step20 (s : MachineState) (hp : s.pc = p20) : Fast s 3 false := by
  have run := run20 s hp True.intro
  let t := b20.res.toState s
  have hp' : t.pc = if BitVec.ult (t.getReg .x18) (t.getReg .x19) then p0 else p21 := rfl
  split at hp'
  · rename_i h
    have hl : t.getReg .x18 < t.getReg .x19 := by simpa [BitVec.ult, BitVec.lt_def] using h
    exact ⟨_,_,_,run,by decide,by decide,⟨rfl,rfl,Or.inl ⟨hp',rfl,hl⟩⟩,by change t.pc = _ ↔ _; rw [hp'];decide⟩
  · rename_i h
    have tail := run21 t hp' True.intro
    have hl : t.getReg .x19 ≤ t.getReg .x18 := by simpa [BitVec.ult, BitVec.le_def] using h
    exact ⟨_,_,_,run.trans tail,by decide,by decide,⟨rfl,rfl,Or.inr (Or.inr ⟨j21 t,rfl,hl⟩)⟩,by rw [j21 t];decide⟩

theorem notLess (a b c d : Word) (h : (if BitVec.ult a b then c else d) = d)
    (hne : c ≠ d) : b.toNat ≤ a.toNat := by
  split at h
  · contradiction
  · rename_i g
    simpa [BitVec.ult] using g

theorem step19 (s : MachineState) (hp : s.pc = p19)
    (h12 : (s.getReg .x12).toNat ≤ 180000) : Fast s 15 (A19 s) := by
  have ho : b19.res.obligs s := safeSlot _ (s.getReg .x7) h12
  have run := run19 s hp ho
  rcases j19 s with h|h
  · rw [(flow19 s).1 h]
    refine Fast.before (n := 0) run rfl rfl rfl (by decide) (by decide) ?_
    exact Fast.live _ h
  · rw [(flow19 s).2 h]
    refine Fast.before (n := 3) run rfl rfl rfl (by decide) (by decide) ?_
    exact step20 (b19.res.toState s) h 
theorem step18 (s : MachineState) (hp : s.pc = p18)
    (h12 : (s.getReg .x12).toNat ≤ 180000) : Fast s 23 (A18 s) := by
  have ho : b18.res.obligs s := safeMask _ h12
  have run := run18 s hp ho
  rcases j18 s with h|h
  · rw [(flow18 s).1 h]
    refine Fast.before (n := 3) run rfl rfl rfl (by decide) (by decide) ?_
    exact step20 (b18.res.toState s) h 
  · rw [(flow18 s).2 h]
    refine Fast.before (n := 15) run rfl rfl rfl (by decide) (by decide) ?_
    exact step19 (b18.res.toState s) h h12
theorem step17 (s : MachineState) (hp : s.pc = p17)
    (h12 : (s.getReg .x12).toNat ≤ 180000) : Fast s 24 (A17 s) := by
  have ho : b17.res.obligs s := True.intro
  have run := run17 s hp ho
  rcases j17 s with h|h
  · rw [(flow17 s).1 h]
    refine Fast.before (n := 3) run rfl rfl rfl (by decide) (by decide) ?_
    exact step20 (b17.res.toState s) h 
  · rw [(flow17 s).2 h]
    refine Fast.before (n := 23) run rfl rfl rfl (by decide) (by decide) ?_
    exact step18 (b17.res.toState s) h h12
theorem step16 (s : MachineState) (hp : s.pc = p16)
    (h12 : (s.getReg .x12).toNat ≤ 180000) : Fast s 24 (A16 s) := by
  have ho : b16.res.obligs s := True.intro
  have run := run16 s hp ho
  have h := j16 s
  rw [flow16 s]
  refine Fast.before (n := 23) run rfl rfl rfl (by decide) (by decide) ?_
  exact step18 (b16.res.toState s) h h12
theorem step15 (s : MachineState) (hp : s.pc = p15)
    (h12 : (s.getReg .x12).toNat ≤ 180000) : Fast s 25 (A15 s) := by
  have ho : b15.res.obligs s := True.intro
  have run := run15 s hp ho
  rcases j15 s with h|h
  · rw [(flow15 s).1 h]
    refine Fast.before (n := 3) run rfl rfl rfl (by decide) (by decide) ?_
    exact step20 (b15.res.toState s) h 
  · rw [(flow15 s).2 h]
    refine Fast.before (n := 24) run rfl rfl rfl (by decide) (by decide) ?_
    exact step16 (b15.res.toState s) h h12
theorem step14 (s : MachineState) (hp : s.pc = p14)
    (h28 : (s.getReg .x28).toNat ≤ 4600000000) (h6 : 26240 ≤ (s.getReg .x6).toNat) (h12 : (s.getReg .x12).toNat ≤ 312) : Fast s 32 (A14 s) := by
  have ho : b14.res.obligs s := True.intro
  have run := run14 s hp ho
  have new12 := rowbound _ _ _ h28 h6 h12
  rcases j14 s with h|h
  · rw [(flow14 s).1 h]
    refine Fast.before (n := 24) run rfl rfl rfl (by decide) (by decide) ?_
    exact step17 (b14.res.toState s) h new12
  · rw [(flow14 s).2 h]
    refine Fast.before (n := 25) run rfl rfl rfl (by decide) (by decide) ?_
    exact step15 (b14.res.toState s) h new12
theorem step13 (s : MachineState) (hp : s.pc = p13)
    (h28 : (s.getReg .x28).toNat ≤ 4600000000) : Fast s 36 (A13 s) := by
  have ho : b13.res.obligs s := True.intro
  have run := run13 s hp ho
  have h := j13 s
  rw [flow13 s]
  refine Fast.before (n := 32) run rfl rfl rfl (by decide) (by decide) ?_
  exact step14 (b13.res.toState s) h h28 (show 26240 ≤ 715200 by decide) (show 0 ≤ 312 by decide)
theorem step12 (s : MachineState) (hp : s.pc = p12)
    (h28 : (s.getReg .x28).toNat ≤ 4600000000) : Fast s 36 (A12 s) := by
  have ho : b12.res.obligs s := True.intro
  have run := run12 s hp ho
  have h := j12 s
  rw [flow12 s]
  refine Fast.before (n := 32) run rfl rfl rfl (by decide) (by decide) ?_
  exact step14 (b12.res.toState s) h h28 (show 26240 ≤ 26240 by decide) (show 0 ≤ 312 by decide)
theorem step11 (s : MachineState) (hp : s.pc = p11)
    (h28 : (s.getReg .x28).toNat ≤ 4600000000) : Fast s 36 (A11 s) := by
  have ho : b11.res.obligs s := True.intro
  have run := run11 s hp ho
  have h := j11 s
  rw [flow11 s]
  refine Fast.before (n := 32) run rfl rfl rfl (by decide) (by decide) ?_
  exact step14 (b11.res.toState s) h h28 (show 26240 ≤ 787200 by decide) (show 312 ≤ 312 by decide)
theorem step10 (s : MachineState) (hp : s.pc = p10)
    (h28 : (s.getReg .x28).toNat ≤ 4600000000) (h29 : (s.getReg .x29).toNat ≤ (s.getReg .x28).toNat) : Fast s 37 (A10 s) := by
  have ho : b10.res.obligs s := True.intro
  have run := run10 s hp ho
  have new28 := lower _ _ h28 h29
  have h := j10 s
  rw [flow10 s]
  refine Fast.before (n := 32) run rfl rfl rfl (by decide) (by decide) ?_
  exact step14 (b10.res.toState s) h new28 (show 26240 ≤ 26496 by decide) (show 312 ≤ 312 by decide)
theorem step9 (s : MachineState) (hp : s.pc = p9)
    (h28 : (s.getReg .x28).toNat ≤ 4600000000) (h29 : (s.getReg .x29).toNat ≤ (s.getReg .x28).toNat) : Fast s 41 (A9 s) := by
  have ho : b9.res.obligs s := True.intro
  have run := run9 s hp ho
  have new28 := lower _ _ h28 h29
  rcases j9 s with h|h
  · rw [(flow9 s).1 h]
    refine Fast.before (n := 36) run rfl rfl rfl (by decide) (by decide) ?_
    exact step11 (b9.res.toState s) h new28
  · rw [(flow9 s).2 h]
    refine Fast.before (n := 37) run rfl rfl rfl (by decide) (by decide) ?_
    have new29 := notLess ((b9.res.toState s).getReg .x28) ((b9.res.toState s).getReg .x29) 4776#64 4756#64 h (by decide)
    exact step10 (b9.res.toState s) h new28 new29
theorem step8 (s : MachineState) (hp : s.pc = p8)
    (h28 : (s.getReg .x28).toNat ≤ 4600000000) (h29 : (s.getReg .x29).toNat ≤ (s.getReg .x28).toNat) : Fast s 45 (A8 s) := by
  have ho : b8.res.obligs s := True.intro
  have run := run8 s hp ho
  have new28 := lower _ _ h28 h29
  rcases j8 s with h|h
  · rw [(flow8 s).1 h]
    refine Fast.before (n := 36) run rfl rfl rfl (by decide) (by decide) ?_
    exact step12 (b8.res.toState s) h new28
  · rw [(flow8 s).2 h]
    refine Fast.before (n := 41) run rfl rfl rfl (by decide) (by decide) ?_
    have new29 := notLess ((b8.res.toState s).getReg .x28) ((b8.res.toState s).getReg .x29) 4792#64 4740#64 h (by decide)
    exact step9 (b8.res.toState s) h new28 new29
theorem step7 (s : MachineState) (hp : s.pc = p7)
    (h12 : s.getReg .x12 = 4160#64) (h27 : s.getReg .x27 = 4992#64) (h28 : (s.getReg .x28).toNat ≤ 301916160) (h6 : (s.getReg .x6).toNat < 2^32) : Fast s 60 (A7 s) := by
  have ho : b7.res.obligs s := by
    change accessValid (s.getReg .x12 + 0#64) 8 = true
    rw [h12]
    decide
  have run := run7 s hp ho
  have new28 : ((b7.res.toState s).getReg .x28).toNat ≤ 4600000000 := by
    let w := s.getMem (s.getReg .x12)
    change ((s.getReg .x28) + (s.getReg .x6) + ((w >>> (18 : Nat)) &&& 127) +
      (((w >>> (25 : Nat)) &&& 15) * s.getReg .x27)).toNat ≤ _
    rw [h27]
    exact next28 _ _ _ h28 h6
  rcases j7 s with h|h
  · rw [(flow7 s).1 h]
    refine Fast.before (n := 36) run rfl rfl rfl (by decide) (by decide) ?_
    exact step13 (b7.res.toState s) h new28
  · rw [(flow7 s).2 h]
    refine Fast.before (n := 45) run rfl rfl rfl (by decide) (by decide) ?_
    have new29 := notLess ((b7.res.toState s).getReg .x28) ((b7.res.toState s).getReg .x29) 4808#64 4724#64 h (by decide)
    exact step8 (b7.res.toState s) h new28 new29
theorem step6 (s : MachineState) (hp : s.pc = p6)
    (h12 : s.getReg .x12 = 4160#64) (h27 : s.getReg .x27 = 4992#64) (h28 : (s.getReg .x28).toNat ≤ 301916160) (h6 : accessValid (s.getReg .x6) 4 = true) : Fast s 61 (A6 s) := by
  have ho := h6
  have run := run6 s hp ho
  have new6 : ((load6 s).getReg .x6).toNat < 2^32 := by
    change ((s.getWord32 (s.getReg .x6)).zeroExtend 64).toNat < _
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
    exact BitVec.isLt _
  have h := j6 s hp
  rw [flow6 s]
  refine Fast.before (n := 60) run rfl rfl rfl (by decide) (by decide) ?_
  exact step7 (load6 s) h h12 h27 h28 new6
theorem step5 (s : MachineState) (hp : s.pc = p5)
    (h12 : s.getReg .x12 = 4160#64) (h1 : s.getReg .x1 = 16736256#64) (h25 : s.getReg .x25 = 10782720#64) (h26 : s.getReg .x26 = 5265#64) (h27 : s.getReg .x27 = 4992#64) : Fast s 84 (A5 s) := by
  have ho : b5.res.obligs s := True.intro
  have run := run5 s hp ho
  have eq28 : (b5.res.toState s).getReg .x28 = rv64_remu (rv64_divu (s.getReg .x7) (s.getReg .x24)) 29 * s.getReg .x25 := rfl
  have eq6 : (b5.res.toState s).getReg .x6 = (rv64_remu (s.getReg .x6) (s.getReg .x26) <<< (2 : Nat)) + s.getReg .x1 := rfl
  rw [h25] at eq28
  rw [h26,h1] at eq6
  have new28 : ((b5.res.toState s).getReg .x28).toNat ≤ 301916160 := by
    rw [eq28]
    exact high28 _
  have new6 : accessValid ((b5.res.toState s).getReg .x6) 4 = true := by
    rw [eq6]
    exact lutaddr _
  have h := j5 s
  rw [flow5 s]
  refine Fast.before (n := 61) run rfl rfl rfl (by decide) (by decide) ?_
  exact step6 (b5.res.toState s) h h12 h27 new28 new6
theorem step4 (s : MachineState) (hp : s.pc = p4)
    (h12 : s.getReg .x12 = 4160#64) (h1 : s.getReg .x1 = 16736256#64) (h25 : s.getReg .x25 = 10782720#64) (h26 : s.getReg .x26 = 5265#64) (h27 : s.getReg .x27 = 4992#64) : Fast s 98 (A4 s) := by
  have ho : b4.res.obligs s := True.intro
  have run := run4 s hp ho
  rcases j4 s with h|h
  · rw [(flow4 s).1 h]
    refine Fast.before (n := 3) run rfl rfl rfl (by decide) (by decide) ?_
    exact step20 (b4.res.toState s) h 
  · rw [(flow4 s).2 h]
    refine Fast.before (n := 84) run rfl rfl rfl (by decide) (by decide) ?_
    exact step5 (b4.res.toState s) h h12 h1 h25 h26 h27
theorem step3 (s : MachineState) (hp : s.pc = p3)
    (h12 : s.getReg .x12 = 4160#64) (h1 : s.getReg .x1 = 16736256#64) (h25 : s.getReg .x25 = 10782720#64) (h26 : s.getReg .x26 = 5265#64) (h27 : s.getReg .x27 = 4992#64) : Fast s 101 (A3 s) := by
  have ho : b3.res.obligs s := by
    change accessValid (s.getReg .x12 + 24#64) 8 = true
    rw [h12]
    decide
  have run := run3 s hp ho
  rcases j3 s with h|h
  · rw [(flow3 s).1 h]
    refine Fast.before (n := 3) run rfl rfl rfl (by decide) (by decide) ?_
    exact step20 (b3.res.toState s) h 
  · rw [(flow3 s).2 h]
    refine Fast.before (n := 98) run rfl rfl rfl (by decide) (by decide) ?_
    exact step4 (b3.res.toState s) h h12 h1 h25 h26 h27
theorem step2 (s : MachineState) (hp : s.pc = p2)
    (h12 : s.getReg .x12 = 4160#64) (h1 : s.getReg .x1 = 16736256#64) (h25 : s.getReg .x25 = 10782720#64) (h26 : s.getReg .x26 = 5265#64) (h27 : s.getReg .x27 = 4992#64) : Fast s 104 (A2 s) := by
  have ho : b2.res.obligs s := by
    change accessValid (s.getReg .x12 + 16#64) 8 = true
    rw [h12]
    decide
  have run := run2 s hp ho
  rcases j2 s with h|h
  · rw [(flow2 s).1 h]
    refine Fast.before (n := 3) run rfl rfl rfl (by decide) (by decide) ?_
    exact step20 (b2.res.toState s) h 
  · rw [(flow2 s).2 h]
    refine Fast.before (n := 101) run rfl rfl rfl (by decide) (by decide) ?_
    exact step3 (b2.res.toState s) h h12 h1 h25 h26 h27
theorem step1 (s : MachineState) (hp : s.pc = p1)
    (h12 : s.getReg .x12 = 4160#64) (h1 : s.getReg .x1 = 16736256#64) (h25 : s.getReg .x25 = 10782720#64) (h26 : s.getReg .x26 = 5265#64) (h27 : s.getReg .x27 = 4992#64) : Fast s 107 (A1 s) := by
  have ho : b1.res.obligs s := by
    change accessValid (s.getReg .x12 + 8#64) 8 = true
    rw [h12]
    decide
  have run := run1 s hp ho
  rcases j1 s with h|h
  · rw [(flow1 s).1 h]
    refine Fast.before (n := 3) run rfl rfl rfl (by decide) (by decide) ?_
    exact step20 (b1.res.toState s) h 
  · rw [(flow1 s).2 h]
    refine Fast.before (n := 104) run rfl rfl rfl (by decide) (by decide) ?_
    exact step2 (b1.res.toState s) h h12 h1 h25 h26 h27
#print axioms step1
end Alias29.Images.Hot
