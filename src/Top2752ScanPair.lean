import Top2752ScanTip

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle merkleNodeOf packHdr0 hiMaskOf nodeHiBit)
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

theorem nodeHiBit_small {x : FieldTree.Node} (h : InMerkle x) : nodeHiBit x = 0 := by
  unfold InMerkle at h
  have lt : x.toNat < 2^128 := lt_of_lt_of_le h (by decide)
  unfold nodeHiBit
  rw [if_neg]
  rw [BitVec.getLsbD, Nat.testBit_eq_false_of_lt lt]
  decide

theorem hiMask_small {x y : FieldTree.Node} (hx : InMerkle x) (hy : InMerkle y) :
    hiMaskOf [x, y] = 0 := by
  rw [Packets.hiMask_two, nodeHiBit_small hx, nodeHiBit_small hy]

end Alias29.U2752.Top.Mem
