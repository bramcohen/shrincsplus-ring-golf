import TopHashCode
import TopTwinsCode
import SignOwnerSeek
import SignLowerSeek

/-! The owner trees and HT0 through HT2 share the matched-pair
instructions. Only the two backwards branches after saving END move. -/

namespace Alias29.U2752.OwnerMatched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {i n m : Nat} {s t u : MachineState}

/-- The indices count instructions from seek. -/
inductive Site : Word → Nat → Prop
  | owner {b : Word} : OwnerSeek.Site b → Site b 90
  | lower {b : Word} : LowerSeek.Site b → Site b (LowerSeek.matchedIndex b)

def code (i : Nat) : List (BitVec 32) :=
  0x24620063 :: (TopHash.code.drop 35 ++ TopTwins.code.take 11 ++
    [0x02040813,0x01022223,
     if i = 90 then 0xe00380e3 else if i = 99 then 0xdc038ee3 else 0xd8038ee3,
     0xfff38813,
     if i = 90 then 0xda0808e3 else if i = 99 then 0xd80806e3 else 0xd40806e3,
     0x0ec0006f])

theorem code_length (i : Nat) : (code i).length = 60 := rfl

theorem Site.image (h : Site b i) : CodeAt Signer.image (loc b i) (code i) := by
  cases h with
  | owner h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  | lower h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- Use the original HT3 instruction offsets for the shared suffix only. -/
def origin (b : Word) (i : Nat) := loc b i - 136

theorem at_entry : origin b i + 136 = loc b i := BitVec.sub_add_cancel _ _

theorem shift (j : Nat) : loc b i + BitVec.ofNat 64 (4*j) = loc b (i+j) := by
  rw [loc,loc,BitVec.add_assoc,Nat.mul_add,BitVec.ofNat_add]

theorem Site.branch (h : Site b i) (pc : s.pc = loc b i) :
    fetch Signer.image s = some (.base (.BEQ .x4 .x6 576)) :=
  (CodeAt.fetch_at h.image 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)).trans rfl

theorem Site.pair (h : Site b i) : TopHash.PairBlock Signer.image (origin b i) := by
  have here : CodeAt Signer.image (origin b i+136) (code i) := by rw [at_entry]; exact h.image
  constructor
  · intro s pc
    rw [at_entry] at pc
    exact ⟨576,h.branch pc⟩
  · have a := CodeAt.sub here 1 12 (by rw [code_length]; decide)
    rw [BitVec.add_assoc] at a
    exact a
  · intro s pc
    exact (CodeAt.fetch_at here 13 0x73 rfl s (by rw [pc,BitVec.add_assoc]; rfl)).trans decode_ecall
  · have a := CodeAt.sub here 14 1 (by rw [code_length]; decide)
    rw [BitVec.add_assoc] at a
    exact a
  · have a := CodeAt.sub here 15 10 (by rw [code_length]; decide)
    rw [BitVec.add_assoc] at a
    exact a
  · have a := CodeAt.sub here 25 18 (by rw [code_length]; decide)
    rw [BitVec.add_assoc] at a
    exact a

theorem Site.twins (h : Site b i) : TopTwins.ScanAt Signer.image (loc b (i+43)) := by
  have a := CodeAt.sub h.image 43 11 (by rw [code_length]; decide)
  rw [shift] at a
  exact a

/-- A root dispatch jumps directly to offer, without a HASH or stores. -/
theorem root (h : Site b i) (pc : s.pc = loc b i) (eq : s.getReg .x4 = s.getReg .x6) :
    Steps Signer.image s 1 1 (s.setPC (loc b (i+144))) := by
  refine .step (h.branch pc) ?_ (.refl _)
  rw [classify_sound (m := .branch .eq .x4 .x6 576) rfl, Micro.exec,CmpOp.eval,eq,
    if_pos (by simp),pc,← shift]
  rfl

end Alias29.U2752.OwnerMatched
