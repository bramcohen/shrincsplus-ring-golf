import SignOfferZeroDraw

set_option debug.skipKernelTC false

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

shrincs_block est1 := symRun {} (region 0x2690 38) 0x2690 38
shrincs_block est2 := symRun {} (region 0x2c58 38) 0x2c58 38
shrincs_block est3 := symRun {} (region 0x31b4 38) 0x31b4 38
shrincs_block cut1 := symRun {} (region 0x2748 5) 0x2748 5
shrincs_block cut2 := symRun {} (region 0x2d10 5) 0x2d10 5
shrincs_block cut3 := symRun {} (region 0x326c 5) 0x326c 5
shrincs_block carry1 := symRun {} (region 0x275c 5) 0x275c 5
shrincs_block carry2 := symRun {} (region 0x2d24 5) 0x2d24 5
shrincs_block carry3 := symRun {} (region 0x3280 5) 0x3280 5
shrincs_block hit1 := symRun {} (region 0x2778 5) 0x2778 5
shrincs_block hit2 := symRun {} (region 0x2d40 5) 0x2d40 5
shrincs_block hit3 := symRun {} (region 0x329c 5) 0x329c 5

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
