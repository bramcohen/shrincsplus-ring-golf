import Alias29HtsStack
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
structure Pre where
  lf : Nat
  coefs : List Nat
  nd : Node

def htLeavesM (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) : OracleComp HashSpec (List (Node × List Node)) := do
  let gs ← seqM (fun g => do
    let co ← match pre with
      | some p => if p.lf / 12 = g then pure p.coefs else coefsM seed l tree g
      | none => coefsM seed l tree g
    seqM (fun j => match pre with
      | some p => if p.lf = 12 * g + j then pure (p.nd, []) else htLeafM l tree (12 * g + j) co ds
      | none => htLeafM l tree (12 * g + j) co ds) (grpLeaves l g) 0) (nGrps l) 0
  pure gs.flatten

/-- `∀ rng ∈ [..], ..` as a conjunction. -/
macro "rngs" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] $(loc)?)

/-- Where the opened leaf goes. -/
def opR (l : Nat) (opn : Option Nat) : Nat × Nat := if opn = none then (0, 0) else (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1)))

/-- What holds at the entry of `ht_tree`; `s` is the state there, `F` the new frame. -/
structure TreeCtx (s : MachineState) (F l tree H M : Nat) (pr op : Word) (seed : BitVec 128) (pre : Option Pre) (opn : Option Nat) (ds : List Nat) : Prop where
  hl : l < 4
  F8 : F % 8 = 0
  Flo : 0xdd30a0 ≤ F
  Fhi : F + 112 ≤ MEMORY_BYTES
  M8 : M % 8 = 0
  Mlo : F + 112 ≤ M
  Mhi : M + 128 ≤ MEMORY_BYTES
  hH : H = 0x50000 ∨ H = 0x100000
  row : MetaR s M l
  seedm : SkSeedInMem s seed
  hpre : ∀ p, pre = some p → p.lf < htN l ∧ InLeaf l p.nd ∧ NodeAt s ADDR_AUTH0 p.nd ∧ CoefAt s coefBufB p.coefs
  hopn : ∀ lf, opn = some lf → lf < htN l ∧ (∀ p, pre = some p → p.lf ≠ lf) ∧ WDigs s ds (htL l)
  hds : ∀ c, ds.getD c 0 < htW l
  hpr : ∀ i < 1000, BitVec.ofNat 64 i = pr ↔ ∃ p, pre = some p ∧ p.lf = i
  hprg : ∀ g < 1000, BitVec.ofNat 64 g = rv64_divu pr 12#64 ↔ ∃ p, pre = some p ∧ p.lf / 12 = g
  hop : ∀ i < 1000, BitVec.ofNat 64 i = op ↔ opn = some i

/-- Memory that the leaf loop may change. -/
def treeW (F l H : Nat) (opn : Option Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), opR l opn, (H + 64, H + 64 * 2 ^ htHeight l), (F - 160, F + 112)]

/-- Before leaf `i`; `xs` are the leaves that are done. -/
structure LeavesInv (F l tree H M : Nat) (pr op : Word) (opn : Option Nat) (s : MachineState) (i : Nat) (xs : List (Node × List Node)) (t : MachineState) : Prop where
  regs : TreeRegs t F l tree H M pr op i
  keep : RegsPreserved treeAll s t
  mem : MemEqOutside (treeW F l H opn) s t
  saved : Saved treeSave F s t
  tab : t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16
  len : xs.length = i
  lt : ∀ x ∈ xs, InLeaf l x.1
  nodes : ∀ j < i, NodeAt t (BitVec.ofNat 64 (H + 32 * leafSlot l j)) (xs.getD j (0, [])).1
  opened : ∀ lf, opn = some lf → lf < i → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((xs.getD lf (0, [])).2.getD c 0)

theorem opR_bd {l : Nat} (hl : l < 4) (opn : Option Nat) : opn = none ∧ opR l opn = (0, 0) ∨
    0x2000 ≤ (opR l opn).1 ∧ (opR l opn).2 ≤ 0x30a0 ∧ opR l opn = (slotA (1 + htChainOff l), slotA (1 + htChainOff l) + 32 * htL l) ∧ opn ≠ none := by
  by_cases h : opn = none
  · left; exact ⟨h, if_pos h⟩
  · right
    simp only [opR, h, if_false]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp [slotA, htChainOff, htL, h]

theorem leafSlot_bd {l i : Nat} (hl : l < 4) (hi : i < htN l) : 2 ≤ leafSlot l i ∧ leafSlot l i < 2 * 2 ^ htHeight l ∧ leafSlot l i < 2048 ∧ shallow l i ≤ htHeight l := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp only [htN, leafSlot, leafIdx, shallow, htHeight, htDeep] at * <;> split_ifs <;> norm_num <;> omega

theorem leafSlot_inj {l i j : Nat} (hl : l < 4) (hi : i < htN l) (hj : j < htN l) (h : i ≠ j) : leafSlot l i ≠ leafSlot l j := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp only [htN, leafSlot, leafIdx, shallow, htHeight, htDeep] at * <;> split_ifs <;> norm_num <;> omega

section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : Layout image T pad) {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
  {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
include C

/-- What the context says stays true in the loop. -/
theorem TreeCtx.still {t : MachineState} (hm : MemEqOutside (treeW F l H opn) s t) : MetaR t M l ∧ SkSeedInMem t seed ∧
    (∀ p, pre = some p → NodeAt t ADDR_AUTH0 p.nd ∧ CoefAt t coefBufB p.coefs) ∧ (opn ≠ none → WDigs t ds (htL l)) := by
  have h1 := opR_bd C.hl opn
  have hL := (htL_bd C.hl).2.1
  have h2 : 2 ^ htHeight l ≤ 1024 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi; have hH := C.hH
  unfold MEMORY_BYTES at hMh
  have K : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat ∧ a.toNat < 0x1600 ∨ 0x6000 ≤ a.toNat ∧ a.toNat < 0x50000 ∨ F + 112 ≤ a.toNat) →
      t.getMem a = s.getMem a := fun a ha => hm a (by
    simp only [treeW]; rngs
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
    rcases h1 with ⟨_, e⟩ | ⟨e1, e2, _⟩
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega)
  refine ⟨?_, ⟨?_, ?_⟩, fun p hp => ⟨?_, ?_⟩, fun h => ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := C.row
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · rw [K _ (by natw; omega)]; exact C.seedm.1
  · rw [K _ (by natw; omega)]; exact C.seedm.2
  · obtain ⟨g1, g2, g3⟩ := (C.hpre p hp).2.2.1
    refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · have hc := (C.hpre p hp).2.2.2
    have hl9 := hc.len
    refine ⟨hc.pos, hc.len, hc.lt, fun i hi => ?_, (K _ (by natw; omega)).trans hc.last⟩
    obtain ⟨g1, g2, g3⟩ := hc.mem i hi
    refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · obtain ⟨lf, hlf⟩ := Option.ne_none_iff_exists'.mp h
    intro c hc
    rw [K _ (by natw; omega)]
    exact (C.hopn lf hlf).2.2 c hc

end

#print axioms TreeCtx.still
end Alias29.Images.FieldTree.Hts
