import Alias29Query
import Alias29HotFrame
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

def saltLo (lo i : Word) := lo+i
def saltHi (lo hi i : Word) :=
  ((hi + if BitVec.ult (lo+i) lo then 1 else 0) <<< (36 : Nat)) >>> (36 : Nat)
def messageWords (s : MachineState) (i : Word) : Nat → Word
  | 0 => 3
  | 1 => saltLo (s.getReg .x8) i
  | 2 => saltHi (s.getReg .x8) (s.getReg .x9) i
  | 3 => s.getMem 4120
  | 4 => s.getMem 4128
  | 5 => s.getMem 4136
  | 6 => s.getMem 4144
  | _ => 0
def message (s : MachineState) (i : Word) : Query := Wire.mkQuery 1 (by decide) (messageWords s i)

def Header (s : MachineState) := s.getMem 4096 = 3 ∧ s.getMem 4152 = 0

theorem input (s : MachineState) (h : Header s) :
    hashInput (beforeHash s) = message s (s.getReg .x18) := by
  refine hashInput_eq_mkQuery (beforeHash s) 4096 1 (by decide) _ rfl rfl (by decide) (by decide) ?_
  intro j hj
  change j < 8 at hj
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  · exact h.1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact h.2

def keepMsg (s : MachineState) :=
  (s.getMem 4096, s.getMem 4120, s.getMem 4128, s.getMem 4136, s.getMem 4144, s.getMem 4152)
theorem keepMsg_response (s : MachineState) (a : BitVec 256) :
    keepMsg (response s a) = keepMsg s := rfl

theorem setup_header (s : MachineState) : Header (boot.res.toState s) := ⟨rfl,rfl⟩
theorem setup_trace (s : MachineState) : keepMsg (boot.res.toState s) =
    (3,s.getMem 48,s.getMem 56,s.getMem 64,s.getMem 72,0) := rfl

def raw (s : MachineState) : BitVec 256 :=
  s.getMem 4184 ++ s.getMem 4176 ++ s.getMem 4168 ++ s.getMem 4160
theorem raw_response (s : MachineState) (a : BitVec 256) : raw (response s a) = a := by
  change a.extractLsb' 192 64 ++ a.extractLsb' 128 64 ++ a.extractLsb' 64 64 ++ a.extractLsb' 0 64 = a
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂:=192) rfl,
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂:=128) rfl,
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂:=64) rfl]
  exact BitVec.extractLsb'_eq_self
#print axioms input
end Alias29.Images.Hot
