import Alias29HtsLeaves
import Alias29RingMetadata
/- Adapted from the 2756 upper tree loop to the Alias29 signing image. -/
namespace Alias29.Images.FieldTree.Hts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside Ret)
open Alias29.Images.Tree (coefBufA coefBufB htN htHeight htDeep shallow leafIdx below_sp shl_ofNat rv64_remu_ofNat leafPos_spec)
open Alias29.Images.FieldTree.Pre (ADDR_AUTH0)
set_option maxRecDepth 6400
set_option maxHeartbeats 325000
set_option linter.unusedSimpArgs false
open Sr
open Alias29.Images.FieldTree.Pre (htCarryT ADDR_UB ubA)
structure TreeU where
  nds : List Node
  mids : List (List Node)
  top : Option ((VT × VT) × BitVec 256)

/-- Tree `l` (0 to 2) with the joint search; `tr`, `lf`, `cr`: tree, leaf and carry of layer `l + 1`. -/
def htTreeU (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) (tr lf cr : Nat) : OracleComp HashSpec TreeU := do
  let lv ← htLeavesM seed l tree pre ds
  let t ← fullUP (upCtx (htCtx l tree (lv.map Prod.fst)) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)
  pure ⟨lv.map Prod.fst, lv.map Prod.snd, t⟩
/-- The leaves of a tree of layer `l`. -/
structure LeavesAt (s : MachineState) (heap : Word) (l : Nat) (nds : List Node) : Prop where
  len : nds.length = htN l
  lt : ∀ x ∈ nds, InLeaf l x
  mem : ∀ lf < htN l, NodeAt s (heap + BitVec.ofNat 64 (32 * (2 ^ (htHeight l - shallow l lf) + leafIdx l lf))) (nds.getD lf 0)
def trCyc (l : Nat) : Nat := nGrps l * 1098550 + 1000
def trBl (l : Nat) : Nat := nGrps l * (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13) + (htShape l).hard

abbrev ADDR_HT_HEAP := 0x100000#64
def HtTreeUSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree tr lf cr : Nat) (pre : Pre) (opn : Nat) (ds : List Nat) (m mu tab : Word), s.pc = Sign.PC_CODE_ht_tree → l < 3 → tree < 2 ^ 64 →
    tr < 2 ^ 64 → lf < htN (l + 1) → cr < htCarryT (l + 1) → UBAt s l tr lf cr mu → UpAt s l mu →
    MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES → SkSeedInMem s seed →
    pre.lf < htN l → InLeaf l pre.nd → NodeAt s ADDR_AUTH0 pre.nd → CoefAt s coefBufB pre.coefs →
    opn < htN l → pre.lf ≠ opn → WDigs s ds (htL l) → (∀ c, ds.getD c 0 < htW l) → StackMS s 304 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = ADDR_HT_HEAP → s.getReg .x13 = BitVec.ofNat 64 pre.lf →
    s.getReg .x14 = BitVec.ofNat 64 opn → s.getReg .x15 = m → s.getReg .x16 = tab →
    SimRun Sign.image s (htTreeU seed l tree (some pre) ds tr lf cr) (trCyc l + msCyc l + PC * mTop l + (trBl l + mTop l)) (fun t r c =>
      Ret s t callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
        (ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), stk s 304]) ∧
      Cost c (trCyc l + msCyc l + PC * mTop l) (trBl l + mTop l) ∧ LeavesAt t ADDR_HT_HEAP l r.nds ∧
      (∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_HT_HEAP (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

#print axioms HtTreeUSpec
end Alias29.Images.FieldTree.Hts
