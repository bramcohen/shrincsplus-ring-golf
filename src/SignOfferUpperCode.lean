import SignOfferZeroDraw

/-! The three upper callbacks share the same instruction offsets.
Each literal multiplier, cutoff and table pointer comes from its own
slice of the 2,752-byte signer image. -/
namespace Alias29.U2752.Signer.OfferUpper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open OfferZero (program region at_region Saved input pair)


inductive Level where
  | one | two | three

def Level.idx : Level → Nat
  | .one => 1 | .two => 2 | .three => 3

theorem Level.lt (l : Level) : l.idx < 4 := by cases l <;> decide

/-- First instruction after the packet HASH. -/
def Level.entry : Level → Word
  | .one => 0x2690 | .two => 0x2c58 | .three => 0x31b4

def Level.splitPC (l : Level) := l.entry + 252
def Level.left : Level → Word
  | .one => 0x26200 | .two => 0x3e200 | .three => 0x27200
def Level.right : Level → Word
  | .one => 0x26e60 | .two => 0x3cf90 | .three => 0x26e68

abbrev est1.res : Result := eval% ((symRun {} (region 0x2690 38) 0x2690 38).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem est1 : (symRun {} (region 0x2690 38) 0x2690 38) = some est1.res := Eq.refl (some est1.res)
#print axioms est1
abbrev est2.res : Result := eval% ((symRun {} (region 0x2c58 38) 0x2c58 38).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem est2 : (symRun {} (region 0x2c58 38) 0x2c58 38) = some est2.res := Eq.refl (some est2.res)
#print axioms est2
abbrev est3.res : Result := eval% ((symRun {} (region 0x31b4 38) 0x31b4 38).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem est3 : (symRun {} (region 0x31b4 38) 0x31b4 38) = some est3.res := Eq.refl (some est3.res)
#print axioms est3
abbrev cut1.res : Result := eval% ((symRun {} (region 0x2748 5) 0x2748 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem cut1 : (symRun {} (region 0x2748 5) 0x2748 5) = some cut1.res := Eq.refl (some cut1.res)
#print axioms cut1
abbrev cut2.res : Result := eval% ((symRun {} (region 0x2d10 5) 0x2d10 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem cut2 : (symRun {} (region 0x2d10 5) 0x2d10 5) = some cut2.res := Eq.refl (some cut2.res)
#print axioms cut2
abbrev cut3.res : Result := eval% ((symRun {} (region 0x326c 5) 0x326c 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem cut3 : (symRun {} (region 0x326c 5) 0x326c 5) = some cut3.res := Eq.refl (some cut3.res)
#print axioms cut3
abbrev carry1.res : Result := eval% ((symRun {} (region 0x275c 5) 0x275c 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem carry1 : (symRun {} (region 0x275c 5) 0x275c 5) = some carry1.res := Eq.refl (some carry1.res)
#print axioms carry1
abbrev carry2.res : Result := eval% ((symRun {} (region 0x2d24 5) 0x2d24 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem carry2 : (symRun {} (region 0x2d24 5) 0x2d24 5) = some carry2.res := Eq.refl (some carry2.res)
#print axioms carry2
abbrev carry3.res : Result := eval% ((symRun {} (region 0x3280 5) 0x3280 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem carry3 : (symRun {} (region 0x3280 5) 0x3280 5) = some carry3.res := Eq.refl (some carry3.res)
#print axioms carry3
abbrev hit1.res : Result := eval% ((symRun {} (region 0x2778 5) 0x2778 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hit1 : (symRun {} (region 0x2778 5) 0x2778 5) = some hit1.res := Eq.refl (some hit1.res)
#print axioms hit1
abbrev hit2.res : Result := eval% ((symRun {} (region 0x2d40 5) 0x2d40 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hit2 : (symRun {} (region 0x2d40 5) 0x2d40 5) = some hit2.res := Eq.refl (some hit2.res)
#print axioms hit2
abbrev hit3.res : Result := eval% ((symRun {} (region 0x329c 5) 0x329c 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hit3 : (symRun {} (region 0x329c 5) 0x329c 5) = some hit3.res := Eq.refl (some hit3.res)
#print axioms hit3

theorem branches (l : Level) :
    OfferZero.Compare (l.entry + 152) (l.entry + 184) .x8 .x9 32 24 := by
  have h := at_region (l.entry + 152) 3 (by cases l <;> decide)
    (by cases l <;> decide) (by cases l <;> decide)
  cases l <;> exact ⟨fun s p => (h.fetch s p).trans rfl, fun s p => (h.tail.fetch s p).trans rfl,
    fun s p => (h.tail.tail.fetch s p).trans rfl, rfl, rfl⟩

/-- Reuse the HT0 five-instruction correction verbatim. -/
theorem adjustment (l : Level) :
    CodeAt program (l.entry + 164) (region 0x21d8 5) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem no (l : Level) :
    CodeAt program (l.entry + 224) [0x00000513,0x00008067] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

#print axioms branches
#print axioms adjustment
end Alias29.U2752.Signer.OfferUpper
