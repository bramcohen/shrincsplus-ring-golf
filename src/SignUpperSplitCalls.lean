import SignUpperSplitSearch

/-! The successful comparison enters the shared divider, then calls
the same half-decoder twice with different table rows. Each JAL and
its link are checked at the original signer address. -/
namespace Alias29.U2752.Signer.UpperDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OfferUpper (Level)
open OfferZero (program region at_region Kept pair divAt)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def firstPC : Level → Word
  | .one => 0x27d4 | .two => 0x2d9c | .three => 0x32f8
def secondPC : Level → Word
  | .one => 0x27e8 | .two => 0x2db0 | .three => 0x3314
def firstCost : Level → Nat
  | .one => 5 | .two => 5 | .three => 7

def normal : Level → Word → Word
  | .one, x => x | .two, x => x | .three, x => x + 0xfffffffffffff000#64

theorem normal_ptr (l : Level) (j : Nat) :
    normal l (ptr (leftBase l) 11 j) = ptr (base l) 11 j := by
  cases l with
  | one | two => rfl
  | three =>
    have eq : ptr (leftBase .three) 11 j = ptr (base .three) 11 j + 4096#64 := by
      unfold ptr
      rw [show leftBase .three + 512 + 11*8192 + j*8 =
          base .three + 512 + 11*8192 + j*8 + 4096 by simp only [leftBase,base]; omega,
        BitVec.ofNat_add]
    rw [normal,eq,BitVec.add_assoc,show 4096#64 + 0xfffffffffffff000#64 = 0#64 from rfl,
      BitVec.add_zero]

abbrev div1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x27d4#64), r10 := (.reg .x11), r11 := (.reg .x12), r12 := (.reg .x15) }, [], []⟩, (.c 0x151c#64), .jump, 4, 4⟩
theorem div1 : (symRun {} (region 0x27c4 4) 0x27c4 4) = some div1.res := by rfl
abbrev div2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x2d9c#64), r10 := (.reg .x11), r11 := (.reg .x12), r12 := (.reg .x15) }, [], []⟩, (.c 0x151c#64), .jump, 4, 4⟩
theorem div2 : (symRun {} (region 0x2d8c 4) 0x2d8c 4) = some div2.res := by rfl
abbrev div3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x32f8#64), r10 := (.reg .x11), r11 := (.reg .x12), r12 := (.reg .x15) }, [], []⟩, (.c 0x151c#64), .jump, 4, 4⟩
theorem div3 : (symRun {} (region 0x32e8 4) 0x32e8 4) = some div3.res := by rfl
abbrev first1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x27e8#64), r11 := (.reg .x8), r13 := (.c 0x42000#64), r14 := (.c 11#64), r19 := (.reg .x12) }, [], []⟩, (.c 0x20b0#64), .jump, 5, 5⟩
theorem first1 : (symRun {} (region 0x27d4 5) 0x27d4 5) = some first1.res := by rfl
abbrev first2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x2db0#64), r11 := (.reg .x8), r13 := (.c 0x42000#64), r14 := (.c 11#64), r19 := (.reg .x12) }, [], []⟩, (.c 0x20b0#64), .jump, 5, 5⟩
theorem first2 : (symRun {} (region 0x2d9c 5) 0x2d9c 5) = some first2.res := by rfl
abbrev first3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x8) (.c 0xfffffffffffff000#64))
  ⟨⟨{ RegFile.init with r1 := (.c 0x3314#64), r7 := (.c 0x1000#64), r8 := e0, r11 := e0, r13 := (.c 0x42000#64), r14 := (.c 11#64), r19 := (.reg .x12) }, [], []⟩, (.c 0x20b0#64), .jump, 7, 7⟩
theorem first3 : (symRun {} (region 0x32f8 7) 0x32f8 7) = some first3.res := by rfl
abbrev second1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x27f8#64), r10 := (.reg .x19), r11 := (.reg .x9), r14 := (.c 11#64) }, [], []⟩, (.c 0x20b0#64), .jump, 4, 4⟩
theorem second1 : (symRun {} (region 0x27e8 4) 0x27e8 4) = some second1.res := by rfl
abbrev second2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x2dc0#64), r10 := (.reg .x19), r11 := (.reg .x9), r14 := (.c 10#64) }, [], []⟩, (.c 0x20b0#64), .jump, 4, 4⟩
theorem second2 : (symRun {} (region 0x2db0 4) 0x2db0 4) = some second2.res := by rfl
abbrev second3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.c 0x3324#64), r10 := (.reg .x19), r11 := (.reg .x9), r14 := (.c 11#64) }, [], []⟩, (.c 0x20b0#64), .jump, 4, 4⟩
theorem second3 : (symRun {} (region 0x3314 4) 0x3314 4) = some second3.res := by rfl

variable {s t : MachineState} {l : Level} {j v : Nat}

private theorem callDiv (p : s.pc = l.splitPC + 56) :
    ∃ t, Steps program s 4 4 t ∧ t.pc = 0x151c ∧ t.getReg .x1 = firstPC l ∧
      Kept s t ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧
      t.getReg .x12 = s.getReg .x15 := by
  cases l
  · exact ⟨_, symRun_sound div1 (at_region 0x27c4 4 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_, symRun_sound div2 (at_region 0x2d8c 4 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_, symRun_sound div3 (at_region 0x32e8 4 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

structure Ranks (l : Level) (s : MachineState) (j v : Nat) : Prop where
  left : s.getReg .x8 = ptr (leftBase l) 11 j
  right : s.getReg .x9 = ptr (base l) (rightN l) (total l-j)
  quo : s.getReg .x10 = BitVec.ofNat 64 (v / rcount l (total l-j))
  rem : s.getReg .x12 = BitVec.ofNat 64 (v % rcount l (total l-j))

theorem bounds (h : v < block l j) :
    0 < rcount l (total l-j) ∧ v / rcount l (total l-j) < lcount l j ∧
    v % rcount l (total l-j) < rcount l (total l-j) := by
  unfold block at h
  have pos : 0 < rcount l (total l-j) := Nat.pos_of_ne_zero (by
    intro z; rw [z, Nat.mul_zero] at h; omega)
  exact ⟨pos,(Nat.div_lt_iff_lt_mul pos).mpr h,Nat.mod_lt _ pos⟩

theorem splitDiv (p : s.pc = l.splitPC + 56) (row : Row l s j v)
    (div : (s.getReg .x15).toNat = rcount l (total l-j))
    (hj : j ≤ total l) (h : v < block l j) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 658 ∧ t.pc = firstPC l ∧
      Kept s t ∧ Ranks l t j v := by
  obtain ⟨t,e,pt,ra,keep,x8,x9,x10,x11,x12⟩ := callDiv p
  obtain ⟨pos,left,_⟩ := bounds h
  have hw : s.getReg .x15 = BitVec.ofNat 64 (rcount l (total l-j)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,← div,Nat.mod_eq_of_lt (s.getReg .x15).isLt]
  obtain ⟨u,k,c,_,cost,f,link,q,_,r,regs,mem⟩ :=
    Alias29.Images.Startup.divmod128_64_spec divAt t pt _ _ _ pos
      (right_bound l _) x10 x11 (x12.trans hw)
  have val : (s.getReg .x11).toNat + (s.getReg .x12).toNat * 2^64 = v := by
    rw [Nat.add_comm]; exact row.index
  have fit := (s.getMem (ptr (leftBase l) 11 j)).isLt
  rw [row.tab.left hj] at fit
  rw [val,Nat.mod_eq_of_lt (left.trans fit)] at q
  rw [val] at r
  rw [ra,show firstPC l &&& ~~~1#64 = firstPC l by cases l <;> decide] at link
  exact ⟨_,_,_,e.trans f,by omega,link,
    keep.trans ⟨regs _ (by decide),regs _ (by decide),mem⟩,
    ⟨(regs _ (by decide)).trans (x8.trans row.left),
     (regs _ (by decide)).trans (x9.trans row.right),q,r⟩⟩

theorem callLeft (l : Level) (p : s.pc = firstPC l) :
    ∃ t, Steps program s (firstCost l) (firstCost l) t ∧
      t.pc = 0x20b0 ∧ t.getReg .x1 = secondPC l ∧ Kept s t ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = normal l (s.getReg .x8) ∧
      t.getReg .x13 = 0x42000 ∧ t.getReg .x14 = 11 ∧
      t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x9 = s.getReg .x9 := by
  cases l
  · exact ⟨_, symRun_sound first1 (at_region 0x27d4 5 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_, symRun_sound first2 (at_region 0x2d9c 5 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_, symRun_sound first3 (at_region 0x32f8 7 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem callRight (l : Level) (p : s.pc = secondPC l) :
    ∃ t, Steps program s 4 4 t ∧ t.pc = 0x20b0 ∧ t.getReg .x1 = screenPC l ∧
      Kept s t ∧ t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧
      t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x14 = BitVec.ofNat 64 (rightN l) := by
  cases l
  · exact ⟨_, symRun_sound second1 (at_region 0x27e8 4 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨_, symRun_sound second2 (at_region 0x2db0 4 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨_, symRun_sound second3 (at_region 0x3314 4 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl⟩

#print axioms splitDiv
#print axioms callLeft
#print axioms callRight
end Alias29.U2752.Signer.UpperDecode
