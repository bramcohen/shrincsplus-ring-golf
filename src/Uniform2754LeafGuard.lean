import Uniform2754QuerySite
import Uniform2754QueryTipMatch
import Uniform2754PackHdrPairRead
import Uniform2754PackHdrSiteRead

/-! UNTESTED. The executable leaf guard: compare the masked site of a WOTS leaf circuit query with the expected one,
check word 1 against the expected tree, and search the actual tips with the bounded node reader. For legal fields
it succeeds exactly when layer, leaf, step and tree are the expected ones and the node is a tip. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- UNTESTED. Masked site check, tree word check and bounded tip search. -/
def leafGuard (q : Query) (site tree n : Nat) (y : Node) : Bool :=
  querySite q == site && (unpackWord q.2 1).toNat == tree && anyNodeAt q n y

/-- UNTESTED. The guard on a WOTS leaf circuit query, against the masked site of another such address. -/
theorem leafGuard_iff (hb : 1 ≤ 1) (l l2 w w2 lf lf2 st st2 : Nat) (es es2 : List Node)
    (hl : l < 16) (hl2 : l2 < 16) (hlf : lf < 4096) (hlf2 : lf2 < 4096) (hst : st < 128) (hst2 : st2 < 128)
    (hw : w < 2 ^ 64) (hlen : es.length ≤ 3) (y : Node) :
    leafGuard (wireCircuit 1 hb KIND_WOTS_LEAF l w lf 0 st es)
        (querySite (wireCircuit 1 hb KIND_WOTS_LEAF l2 w2 lf2 0 st2 es2)) w2 es.length y = true ↔
      ((l = l2 ∧ lf = lf2 ∧ st = st2 ∧ w = w2) ∧ y ∈ es) := by
  simp only [leafGuard, Bool.and_eq_true, beq_iff_eq, anyNodeAt_leaf hb l w lf st es hlen y,
    wireCircuit_word1 1 hb KIND_WOTS_LEAF l w lf 0 st es hw]
  unfold querySite
  rw [wireCircuit_word0, wireCircuit_word0, packHdr0_low40, packHdr0_low40]
  constructor
  · rintro ⟨⟨e, t⟩, m⟩
    exact ⟨⟨by omega, by omega, by omega, t⟩, m⟩
  · rintro ⟨⟨rfl, rfl, rfl, rfl⟩, m⟩
    exact ⟨⟨rfl, rfl⟩, m⟩

#print axioms leafGuard_iff
end Alias29.Images.FieldTree
