import SignImage2752
import Alias29StartBase
import Alias29RvTactic

set_option debug.skipKernelTC false

/-! The setup, one heap visit and the back edge of `save_top` in
generators/sign_image_2752.py, checked against the 2,752 signer. -/

namespace Alias29.U2752.Signer.SaveTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

def seedCode : List (BitVec 32) :=
  [0x000501b7, 0x0511a023, 0x0721a023, 0x00200213]

def readCode : List (BitVec 32) := [0x00521293, 0x00518333, 0x00036383]

def moveCode : List (BitVec 32) :=
  [0x0003b503, 0x00a33023, 0x0083b503, 0x00a33423, 0x0103b503, 0x00a33823,
   0x19c00593, 0x02b27063]

def linkCode : List (BitVec 32) :=
  [0x005302b3, 0x00a2a023, 0x02055513, 0x02a2a023, 0x00532823, 0x02028293, 0x00532a23]

def nextCode : List (BitVec 32) := [0x00120213, 0x33800593, 0xfab268e3]

private def code := seedCode ++ readCode ++ moveCode ++ linkCode ++ nextCode

private theorem code_at : CodeAt image 0x1018 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem seed_at : CodeAt image 0x1018 seedCode := CodeAt.sub code_at 0 4 (by decide)
theorem read_at : CodeAt image 0x1028 readCode := CodeAt.sub code_at 4 3 (by decide)
theorem move_at : CodeAt image 0x1034 moveCode := CodeAt.sub code_at 7 8 (by decide)
theorem link_at : CodeAt image 0x1054 linkCode := CodeAt.sub code_at 15 7 (by decide)
theorem next_at : CodeAt image 0x1070 nextCode := CodeAt.sub code_at 22 3 (by decide)

shrincs_block seed := symRun {} seedCode 0x1018 4
shrincs_block pointers := symRun {} readCode 0x1028 3
shrincs_block transfer := symRun {noAlias := true} moveCode 0x1034 8
shrincs_block links := symRun {noAlias := true} linkCode 0x1054 7
shrincs_block advance := symRun {} nextCode 0x1070 3

#print axioms seed_at
#print axioms next_at
end Alias29.U2752.Signer.SaveTop
