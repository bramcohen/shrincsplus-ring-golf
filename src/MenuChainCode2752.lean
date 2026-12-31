import MenuChainSpec2752

/-! Executable owner-menu chain from 0x7028 through the return at 0x7160. -/

namespace Alias29.U2752.Signer.MenuChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

def code : List (BitVec 32) :=
  [0x01720eb3, 0x018b0f13, 0x700c0c13, 0x00033683, 0x00833703, 0x01033783, 0x0003b803,
   0x0083b883, 0x0103b903, 0x01820e33, 0x01c53423, 0x03e81313, 0x00653c23, 0x00285313,
   0x03e89393, 0x00736333, 0x02653023, 0x0028d313, 0x03e91393, 0x00736333, 0x03f69393,
   0x00736333, 0x02653423, 0x0016d313, 0x03f71393, 0x00736333, 0x02653823, 0x00175313,
   0x03f79393, 0x00736333, 0x02653c23, 0x00000073, 0x00063683, 0x00863703, 0x01063303,
   0x02337333, 0x00771713, 0x00775713, 0x03931393, 0x00776733, 0x00735793, 0x020e1e13,
   0x020e5e13, 0x0680006f, 0xf00e0e13, 0x01c53423, 0x00053c23, 0x02053023, 0x03f69313,
   0x02653423, 0x0016d313, 0x03f71393, 0x00736333, 0x02653823, 0x00175313, 0x03f79393,
   0x00736333, 0x02653c23, 0x00000073, 0x00063683, 0x00863703, 0x01063303, 0x02337333,
   0x00771713, 0x00775713, 0x03931393, 0x00776733, 0x00735793, 0x08300193, 0x01de1863,
   0x00df3023, 0x00ef3423, 0x00ff3823, 0xf9c266e3, 0x00db3023, 0x00eb3423, 0x00fb3823,
   0x023b3c23, 0x00008067]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem code_at : CodeAt image 28712 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def part (k n : Nat) := (code.drop k).take n

abbrev pairPrep.res : Result := eval% ((symRun {} (part 0 31) 28712#64 31).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pairPrep : (symRun {} (part 0 31) 28712#64 31) = some pairPrep.res := Eq.refl (some pairPrep.res)
#print axioms pairPrep
abbrev pairRead.res : Result := eval% ((symRun {} (part 32 12) 28840#64 12).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pairRead : (symRun {} (part 32 12) 28840#64 12) = some pairRead.res := Eq.refl (some pairRead.res)
#print axioms pairRead
abbrev unaryPrep.res : Result := eval% ((symRun {} (part 44 14) 28888#64 14).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem unaryPrep : (symRun {} (part 44 14) 28888#64 14) = some unaryPrep.res := Eq.refl (some unaryPrep.res)
#print axioms unaryPrep
abbrev unaryRead.res : Result := eval% ((symRun {} (part 59 10) 28948#64 10).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem unaryRead : (symRun {} (part 59 10) 28948#64 10) = some unaryRead.res := Eq.refl (some unaryRead.res)
#print axioms unaryRead
abbrev saveMark.res : Result := eval% ((symRun {} (part 70 3) 28992#64 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem saveMark : (symRun {} (part 70 3) 28992#64 3) = some saveMark.res := Eq.refl (some saveMark.res)
#print axioms saveMark
abbrev finish.res : Result := eval% ((symRun {} (part 74 5) 29008#64 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem finish : (symRun {} (part 74 5) 29008#64 5) = some finish.res := Eq.refl (some finish.res)
#print axioms finish

variable {s t : MachineState} {hdr p : Word} {base d nonce n : Nat}

theorem Span.add (h : Span p n) {k : Nat} (hk : k ≤ n) :
    (p + w k).toNat = p.toNat+k := by
  obtain ⟨al,ok⟩ := h
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem Span.valid (h : Span p n) {k : Nat} (al : k%8 = 0) (hi : k+8 ≤ n) :
    accessValid (p + w k) 8 = true := by
  have eq := h.add (k := k) (by omega)
  obtain ⟨hal,ok⟩ := h
  apply accessValid_of_nat
  · unfold MEMORY_BYTES; omega
  · omega

structure Current (s : MachineState) (x : Triple) : Prop where
  lo : s.getReg .x13 = x.lo
  mid : s.getReg .x14 = x.mid
  hi : s.getReg .x15 = x.hi

def Scratch (s t : MachineState) := ∀ z : Word, Outside z → t.getMem z = s.getMem z

theorem Scratch.trans {u : MachineState} (h : Scratch s t) (g : Scratch t u) :
    Scratch s u := fun z hz => (g z hz).trans (h z hz)

def smallRegs : List Reg := [.x6,.x7,.x13,.x14,.x15,.x28]

end Alias29.U2752.Signer.MenuChain
