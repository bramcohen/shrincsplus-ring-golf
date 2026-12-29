import SignLogSlice2752
import SignLowerStartup

/-! See docs/reduction/SignLogHeadSeek2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open LowerFrames (choose resumePC low ports1 ports2)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def portOffers (l : Layer) : Word := choose l 1100000 1090041 1328199

def portCode (l : Layer) : List (BitVec 32) :=
  [0x000b21b7,choose l 0x0010d437 0x0010a437 0x00144437,choose l 0x8e040413 0x1f940413 0x44740413,
   0x0081a823,0x00000293,0x00002537,0x04000593,0x04050613,0x0081b403,0x00853423]

theorem port_at (l : Layer) : CodeAt image (resumePC l) (portCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private def zeroResult : Result :=
  (symRun {} (portCode .ht0) (resumePC .ht0) 10).get (by decide)

private def ports (l : Layer) := choose l zeroResult ports1.res ports2.res

private theorem ports_exec (l : Layer) :
    symRun {} (portCode l) (resumePC l) 10 = some (ports l) := by
  cases l
  · exact ports2
  · exact ports1
  · rfl

variable {s t : MachineState} {l : Layer}

structure Ports (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = LowerFrames.start l
  control : t.getReg .x3 = 0xb2000
  mode : t.getReg .x5 = 0
  packet : t.getReg .x10 = 0x2000
  size : t.getReg .x11 = 64
  output : t.getReg .x12 = 0x2040
  index : t.getMem 0x2008 = s.getMem 0xb2008
  count : t.getMem 0xb2010 = low (s.getMem 0xb2010) (portOffers l)
  mem : ∀ a, a ≠ 0x2008 → a ≠ 0xb2010 → t.getMem a = s.getMem a
  kept : RegsPreserved [.x3,.x5,.x8,.x10,.x11,.x12] s t

theorem ports_run {im : Image} (code : CodeAt im (resumePC l) (portCode l)) (hp : s.pc = resumePC l) : ∃ t, Steps im s 10 10 t ∧ Ports l s t := by
  have ok : (ports l).obligs s := by cases l <;> trivial
  have run : Steps im s 10 10 ((ports l).toState s) := by
    have h := symRun_sound (ports_exec l) code s hp ok
    cases l <;> exact h
  have mem (a : Word) : ((ports l).toState s).getMem a =
      if a = 0x2008 then s.getMem 0xb2008 else if a = 0xb2010 then
        low (s.getMem 0xb2010) (portOffers l) else s.getMem a := by cases l <;> rfl
  refine ⟨_,run,by cases l <;> rfl,by cases l <;> rfl,by cases l <;> rfl,by cases l <;> rfl,
    by cases l <;> rfl,by cases l <;> rfl,?_,?_,?_,
    SymState.regsPreserved (st := (ports l).st) (by cases l <;> rfl) s _⟩
  · rw [mem,if_pos rfl]
  · rw [mem,if_neg (by decide),if_pos rfl]
  · intro a h1 h2
    rw [mem,if_neg h1,if_neg h2]

end Alias29.U2752.SignerLog.Scan.PathWindow
