import Uniform2754PackHdrLeafKind

/-! UNTESTED. Two WOTS leaf replay queries whose header words agree in the low 40 bits have the same layer, leaf
and step, whatever their tree words and arguments are. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Equal low 40 bits of two WOTS leaf replay header words give equal layer, leaf and step, for legal
fields. -/
theorem wireRep_leaf_site_read (l l2 w w2 lf lf2 j j2 : Nat) (x x2 : BitVec 256)
    (hl : l < 16) (hl2 : l2 < 16) (hlf : lf < 4096) (hlf2 : lf2 < 4096) (hj : j < 128) (hj2 : j2 < 128)
    (e : (unpackWord (wireRep KIND_WOTS_LEAF l w lf 0 j x).2 0).toNat % 2 ^ 40 =
      (unpackWord (wireRep KIND_WOTS_LEAF l2 w2 lf2 0 j2 x2).2 0).toNat % 2 ^ 40) :
    l = l2 ∧ lf = lf2 ∧ j = j2 := by
  rw [wireRep_word0, wireRep_word0, packHdr0_low40, packHdr0_low40] at e
  omega

#print axioms wireRep_leaf_site_read
end Alias29.Images.FieldTree
