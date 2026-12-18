import Alias29TreeLeafCodes
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
open Alias29.Images.Tree (htN below_sp coefBufA coefBufB)
open Alias29.Images.Tree (shl_ofNat)
namespace Sparse
abbrev Slots := List (List Node)
abbrev Cache := List Slots
abbrev Run := Nat → Nat → Node → OracleComp HashSpec Node

/-- Run one chain once. Positions 0..5 are eight apart, position 6 is the end. -/
def saveM (run : Run) (x : Node) : OracleComp HashSpec (Node × List Node) := do
  let a ← run 0 8 x
  let b ← run 8 8 a
  let c ← run 16 8 b
  let d ← run 24 8 c
  let e ← run 32 8 d
  let y ← run 40 2 e
  pure (y, [x, a, b, c, d, e, y])

/-- First projection is the usual leaf with the empty word, including its ends. -/
def leafM (lf : Nat) (co : List Nat) : OracleComp HashSpec ((Node × List Node) × Slots) := do
  let cs ← seqM (fun c => saveM (htChainM 3 0 lf c) (startOf co lf c)) (foldA 3) 0
  let ts ← seqM (fun c => saveM (foldChainM 3 0 lf c (cs.map Prod.fst)) (startOf co lf c)) 3 (foldA 3)
  let ans ← hQuery (wireFoldLeaf 3 0 lf (ts.map Prod.fst))
  let nd ← leafFinM 3 0 lf ans
  pure ((nd, (cs ++ ts).map Prod.fst), (cs ++ ts).map Prod.snd)


end Sparse
namespace SparseAt
def addr (lf c k : Nat) := 0xde0000 + 224 * (22 * lf + c) + 32 * k

theorem bounds {lf c k : Nat} (hl : lf < htN 3) (hc : c < htL 3) (hk : k < 7) :
    addr lf c k % 32 = 0 ∧ 0xde0000 ≤ addr lf c k ∧
    addr lf c k + 32 ≤ 0xfcfb00 ∧ 0xfcfb00 + 528 ≤ 0xff0000 := by
  change lf < 412 at hl
  change c < 22 at hc
  unfold addr
  omega
theorem calls :
    CallAt Sign.image (Sign.PC_CODE_SG_ht_leaf + 0x114#64) Sign.PC_CODE_open_pad ∧
    LeafJmpAt Sign.image (Sign.PC_CODE_open_pad + 8#64) Sign.PC_CODE_run_fold ∧
    CallAt Sign.image (Sign.PC_CODE_open_pad + 0x74#64) Sign.PC_CODE_run_fold :=
  ⟨tree_entSG.ht_leaf_c3,
    ⟨0x0b10006f#32, 2224#21, CodeAt.sub Sections.sign_CODE_open_pad_at 2 1 (by decide), rfl, rfl⟩,
    ⟨0x045000ef#32, 2116#21, CodeAt.sub Sections.sign_CODE_open_pad_at 29 1 (by decide), rfl, rfl⟩⟩
end SparseAt
namespace FtsOwn
/-- `SimRun` in sign with one number `K` for the steps and for the cycles besides the hash calls, and at most `B` compressions. -/
def Run (s : MachineState) {α : Type} (p : OracleComp HashSpec α) (K B : Nat) (P : MachineState → α → Prop) : Prop :=
  SimRun Sign.image s p K (fun t a c => P t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K ∧ c.blocks ≤ B ∧ c.calls = c.blocks)

variable {α β : Type} {s t : MachineState} {K K' B B' : Nat}

theorem Run.mono {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} (h : Run s p K B P) (hK : K ≤ K') (hB : B ≤ B') (hP : ∀ t a, P t a → Q t a) :
    Run s p K' B' Q := SimRun.conseq h hK fun t a c hc _ => ⟨hP t a hc.1, by omega, by omega⟩

theorem Run.ret {a : α} {P : MachineState → α → Prop} (h : P s a) : Run s (pure a) 0 0 P :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c hc _ => by
    obtain ⟨rfl, rfl, rfl⟩ := hc; exact ⟨h, Nat.zero_le _, le_rfl, rfl⟩

theorem Run.steps {p : OracleComp HashSpec α} {P : MachineState → α → Prop} {k c : Nat} (hs : Steps Sign.image s k c t) (hk : k ≤ c) (h : Run t p K B P) :
    Run s p (c + K) B P :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c' hc _ => by
    obtain ⟨c1, ⟨h1, h2, h3⟩, _, rfl⟩ := hc
    exact ⟨h1, by simp only [ExecCost.add, Nat.zero_add]; omega, by simp only [ExecCost.add, Nat.zero_add]; omega⟩

theorem Run.bind {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : Run s p K B P) (h' : ∀ t a, P t a → Run t (f a) K' B' Q) : Run s (p >>= f) (K + K') (B + B') Q :=
  (SimRun.bind h (P₂ := fun _ _ _ t a c => Q t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K' ∧ c.blocks ≤ B' ∧ c.calls = c.blocks)
    fun t a _ hc _ => h' t a hc.1).conseq le_rfl fun u b c hc _ => by
    obtain ⟨_, _, c1, c2, ⟨_, h2, h3⟩, _, ⟨h4, h5, h6⟩, _, rfl⟩ := hc
    exact ⟨h4, by simp only [ExecCost.add, Nat.mul_add]; omega, by simp only [ExecCost.add]; omega⟩

/-- Ordinary steps after a run. -/
theorem Run.andThen {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} {c : Nat} (h : Run s p K B P)
    (h' : ∀ t a, P t a → ∃ u k, k ≤ c ∧ Steps Sign.image t k c u ∧ Q u a) : Run s p (K + c) B Q := by
  have h2 : Run s (p >>= pure) (K + c) (B + 0) Q := Run.bind h fun t a ha => by
    obtain ⟨u, k, hk, hs, hq⟩ := h' t a ha
    exact Run.steps hs hk (Run.ret hq)
  rwa [bind_pure] at h2

theorem shl_nat (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem shr_nat {a : Nat} (k : Nat) (h : a < 2 ^ 64) : BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  have : a / 2 ^ k ≤ a := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this, fun h => by rw [h]⟩

theorem ult_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem av8 {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)

theorem av1 {a : Nat} (h : a + 1 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 1 = true :=
  accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h) (Nat.mod_one _)

/-- The frame of a run, at an address given as a number. -/
theorem mem_nat {rs : List (Nat × Nat)} (h : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64) (hr : ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h _ (by rwa [bv_ofNat_toNat_of_lt ha])

/-- A node at an address given as a number. -/
def Nd (s : MachineState) (a : Nat) (nd : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 nd ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 nd ∧
    s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 (nodeHiBit nd)

theorem nd_iff {a : Nat} {nd : Node} : NodeAt s (BitVec.ofNat 64 a) nd ↔ Nd s a nd := by simp only [NodeAt, Nd, bv_ofNat_add]

theorem Nd.frame {rs : List (Nat × Nat)} {a : Nat} {nd : Node} (h : Nd s a nd) (hm : MemEqOutside rs s t) (ha : a + 24 ≤ 2 ^ 64)
    (hr : ∀ r ∈ rs, a + 24 ≤ r.1 ∨ r.2 ≤ a) : Nd t a nd :=
  ⟨(mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.1, (mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.2.1,
    (mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.2.2⟩

/-- Three stores write a node. -/
theorem store3 {k0 k1 k2 : Addr} {v0 v1 v2 : E} {a : Nat} {nd : Node} (ht : ∀ x, t.getMem x = memEval s [(k2, v2), (k1, v1), (k0, v0)] x)
    (ha : a + 24 ≤ 2 ^ 64) (h0 : k0.eval s = BitVec.ofNat 64 a) (h1 : k1.eval s = BitVec.ofNat 64 (a + 8)) (h2 : k2.eval s = BitVec.ofNat 64 (a + 16))
    (e0 : v0.eval s = nodeLo0 nd) (e1 : v1.eval s = nodeLo1 nd) (e2 : v2.eval s = BitVec.ofNat 64 (nodeHiBit nd)) :
    Nd t a nd ∧ MemEqOutside [(a, a + 24)] s t := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · rw [ht]; simp only [memEval, h0, h1, h2, e0]
    rw [if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e1]
    rw [if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e2, if_true]
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 24 → x ≠ BitVec.ofNat 64 (a + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    rw [ht]; simp only [memEval, h0, h1, h2]
    rw [if_neg (hn 16 (by omega)), if_neg (hn 8 (by omega)), if_neg (by simpa using hn 0 (by omega))]

/-! ### Frames -/

/-- `t` differs from `s` only in registers `cl` and memory `rs`. -/
def Fr (cl : List Reg) (rs : List (Nat × Nat)) (s t : MachineState) : Prop := RegsPreserved cl s t ∧ MemEqOutside rs s t

theorem Fr.refl (cl : List Reg) (rs : List (Nat × Nat)) (s : MachineState) : Fr cl rs s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Every range of `rs` lies inside one of `rs'`. -/
def Sub (rs rs' : List (Nat × Nat)) : Prop := ∀ r ∈ rs, ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.2 ≤ r'.2

theorem Sub.refl (rs : List (Nat × Nat)) : Sub rs rs := fun r h => ⟨r, h, le_rfl, le_rfl⟩

theorem Fr.weaken {cl cl' : List Reg} {rs rs' : List (Nat × Nat)} (h : Fr cl rs s t) (hc : ∀ r ∈ cl, r ∈ cl') (hr : Sub rs rs') : Fr cl' rs' s t :=
  ⟨h.1.mono hc, h.2.mono fun a ha r hr' => by obtain ⟨r', h1, h2, h3⟩ := hr r hr'; have := ha r' h1; omega⟩

theorem Fr.trans {u : MachineState} {cl : List Reg} {rs : List (Nat × Nat)} (h : Fr cl rs s t) (h' : Fr cl rs t u) : Fr cl rs s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) fun _ h => h, h.2.trans h'.2⟩
theorem frR {r : Result} {cl : List Reg} (h : regFilePreserved cl r.st.regs = true) (hm : r.st.mem = []) (rs : List (Nat × Nat)) : Fr cl rs s (r.toState s) :=
  ⟨SymState.regsPreserved h s _, fun a _ => SymState.memEq_of_nil hm s _ a⟩

open Lean.Parser.Tactic in
/-- Evaluate the registers, checks and jumps of a block; addresses become sums of numbers. -/
macro "ev " "[" xs:simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, $xs,*])

theorem Nd.w0 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a) : s.getMem (BitVec.ofNat 64 b) = nodeLo0 nd := e ▸ h.1
theorem Nd.w1 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a + 8) : s.getMem (BitVec.ofNat 64 b) = nodeLo1 nd := e ▸ h.2.1
theorem Nd.w2 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a + 16) : s.getMem (BitVec.ofNat 64 b) = BitVec.ofNat 64 (nodeHiBit nd) := e ▸ h.2.2
theorem getD_push {α : Type} (as : List α) (a d : α) (j : Nat) : (as ++ [a]).getD j d = if j < as.length then as.getD j d else if j = as.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl
end FtsOwn

#print axioms FtsOwn.Run.bind

end Alias29.Images.FieldTree
