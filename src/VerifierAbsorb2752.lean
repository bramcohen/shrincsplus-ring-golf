import VerifierAbsorbGroups
import VerifierAbsorbFields
import VerifierPairEntry
import VerifierPairLater
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000
open Alias29.Images.Startup (nodeLo0 nodeLo1)
open Keygen.RootPackets (Pair)
structure AtLeaf (s z : MachineState) (l : Fin 4) (v : Draw.Entry l.val) (ys : Ends) : Prop
  extends Live s z l v .last 9 ys where
 saved : z.getMem 4400 = s.getReg .x24
 lo : z.getMem 4416 = nodeLo0 (BitVec.ofNat 128 (LayerCheck.sibling s l v))
 hi : z.getMem 4424 = nodeLo1 (BitVec.ofNat 128 (LayerCheck.sibling s l v))
 small : LayerCheck.sibling s l v < LayerCheck.radix l
 tables : RankFront.Loaded z
 records : ∀ p : Word, 8192 ≤ p.toNat → p.toNat < 13824 → z.getMem p = s.getMem p
variable {s t o u w z : MachineState} {l : Fin 4} {v : Draw.Entry l.val}
 {p : Pair} {x : BitVec 144} {ys zs : Ends}
theorem AtLeaf.entry (a : AtLeaf s z l v ys) :
  z.pc = 10772 ∧ z.getReg .x20 = src ((layer l.val).plain+6) 0 ∧
  z.getReg .x25 = BitVec.ofNat 64 ((layer l.val).plain+9) ∧
  (z.getReg .x24).toNat < 2^((layer l.val).plain+9) :=
 ⟨a.pc,a.endpointPtr,a.pos,a.mask⟩
attribute [local irreducible] allEnds image Riscv.execute
#print axioms AtLeaf.entry
end Alias29.U2752.Verifier.Absorb
