import SignLogCapBootFront2752
import SignTopTokens
import SignSelectedSetup

/-! See docs/reduction/SignLogIndexedBootProof2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Signer.Scan
open Signer.TopTokens (Stored)
set_option autoImplicit false

structure BootFrame (entry tree : MachineState) (h : Hash) (p : Node × Node)
    (s : MachineState) : Prop where
  pc : bootStop s
  state : s.getReg .x2 = 0x18d0
  counter : s.getMem 0x18d0 = 0
  paid : s.getMem 0x18d8 = 0
  log : s.getMem SignerLog.Log.LOG = 0
  bitmap : Bitmap.inv [] (Bitmap.mem s)
  saved : Saved entry h s
  table : Alias29.Images.Hot.Table s
  tokens : Stored s p
  identity : chosenPair tree = p
  path : SavedPath.Data tree s
  high : ∀ x : Word, 0xff6000 ≤ x.toNat → s.getMem x = entry.getMem x
  seed : ∀ x : Word, x = 16 ∨ x = 24 → s.getMem x = entry.getMem x
  counts : allCounts (Bitmap.mem s)

end Alias29.U2752.LogCap
