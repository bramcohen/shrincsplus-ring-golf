import Uniform2754PackHdrWire
import Uniform2754PackHdrLayer

/-! UNTESTED. At the actual WOTS leaf circuit query, equal masked sites of two headers give the same layer, leaf and
nonce, for arbitrary node lists. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Two WOTS leaf circuit queries, with arbitrary node lists, whose word 0 agrees in the low 40 bits,
have the same layer, the same leaf and the same nonce, for legal leaf and nonce. -/
theorem wireCircuit_leaf_site_read (blocks blocks2 : Nat) (hb : 1 ≤ blocks) (hb2 : 1 ≤ blocks2)
    (l l2 : Fin 4) (word1 word12 lf lf2 nonce nonce2 : Nat) (es es2 : List Node)
    (hlf : lf < 4096) (hlf2 : lf2 < 4096) (hn : nonce < 128) (hn2 : nonce2 < 128)
    (e : (unpackWord (wireCircuit blocks hb KIND_WOTS_LEAF l.val word1 lf 0 nonce es).2 0).toNat % 2 ^ 40 =
      (unpackWord (wireCircuit blocks2 hb2 KIND_WOTS_LEAF l2.val word12 lf2 0 nonce2 es2).2 0).toNat % 2 ^ 40) :
    l = l2 ∧ lf = lf2 ∧ nonce = nonce2 := by
  rw [wireCircuit_word0, wireCircuit_word0] at e
  exact packHdr0_site_layer l l2 lf lf2 nonce nonce2 _ _ hlf hlf2 hn hn2 e

#print axioms wireCircuit_leaf_site_read
end Alias29.Images.FieldTree
