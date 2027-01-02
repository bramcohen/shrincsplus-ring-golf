import Alias29SrLazyHash
/- Adapted from 2756 Match search routines. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrLazy

/-!
# Tree search, part 4: the lazy phase is `fillP`

`PutS` (`m1_put` to `m1_look` of the parent) and `PairS` (`m1_pair` to `m1_put`) are the two pieces without control flow. `next_spec` is the induction over the tree.

**Changed 01:08:** in `PutS`, `Same` also keeps the state words 1 to 3 of the child. **Changed 01:06:** `PutS` and `PairS` end with one more part, `Keep T s t`. `LazyTop` (SrTop) needs it: `Env` says nothing about x3 and x4, `Same` nothing about addresses
from `MEMORY_BYTES` on.

**Budget.** `rem` is the number of entries that a subtree can still make, `pot` their own cycles: `cT` for a nonce node, `cJ` for a join, as in `bound.py` (169, 206). Of
these, `cP` (`m1_put`, and the `m1_look` that led to the node) are spent by the parent. A failed way down costs at most `fz`.
-/

namespace Alias29.Images.FieldTree.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp Alias29.Images.Startup
open Alias29.Images.Pk (allClob hashBufRange)
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.FieldTree
open Alias29.Images.FieldTree

set_option maxRecDepth 8000

namespace Z

/-! ### Budget -/

def rem : Tr → PSt → Nat
  | .tip r, .tip es => r - es.length
  | .join _ n tl tr, .join es l r _ _ => (n - es.length) + rem tl l + rem tr r
  | _, _ => 0
def fz : Tr → Nat
  | .tip _ => 6
  | .join _ _ l r => 14 + max (fz l) (fz r)
/-- `m1_put` with its routines, and the `m1_look` before. -/
abbrev cP : Nat := 89 + 8
abbrev cT : Nat := 159
abbrev cJ : Nat := 206
def pot : Tr → PSt → Nat
  | .tip r, .tip es => cT * (r - es.length)
  | .join _ n tl tr, .join es l r _ _ => cJ * (n - es.length) + pot tl l + pot tr r
  | _, _ => 0

/-! ### The two pieces -/

/-- An entry in a0, a1, a2. -/
def ERegs (s : MachineState) (e : PEnt) : Prop :=
  s.getReg .x10 = nodeLo0 e.v ∧ s.getReg .x11 = nodeLo1 e.v ∧ nodeHiBit e.v = 0 ∧ s.getReg .x12 = BitVec.ofNat 64 (e.li + 2 ^ 16 * e.ri) ∧ e.li < 2 ^ 16 ∧ e.ri < 2 ^ 16

/-- Same memory except scratch and the addresses in `A`. -/
def Same (T : Tab) (A : Nat → Prop) (s t : MachineState) : Prop := ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ A a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

/-- The registers of the caller apart from those that `ms_search` saves, and all memory outside the search. -/
def Keep (T : Tab) (s t : MachineState) : Prop :=
  RegsPreserved Pk.allClob s t ∧ MemEqOutside [(0x1000, 0x1060), (0x110000, srTabHi), (T.F + 112, T.F + 144)] s t

/-- `m1_put` at the child `i` of `p` that half-step `st` of `p` reads, to `m1_look` at `p`. `es`: entries of `i`, all linked; `ds`: entries of the sibling, all linked. -/
def PutS (image : Image) (b : Word) (T : Tab) : Prop :=
  ∀ (s : MachineState) (p st n : Nat) (e : PEnt) (es ds : List PEnt), s.pc = ad b 63 → Env T s → 1 ≤ p → p < T.tip0 →
    AtS T s (2 * p + st % 2) es.length → ERegs s e → es.length < T.room (2 * p + st % 2) → es.length = st / 2 → ds.length = (st + 1) / 2 →
    NodeL T s (2 * p + st % 2) es.length es → NodeL T s (2 * p + (st + 1) % 2) ds.length ds →
    s.getMem (BitVec.ofNat 64 (Tab.sa p)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 st →
    ∃ t m k, m ≤ 89 ∧ k ≤ 89 ∧ Steps image s m k t ∧ t.pc = ad b 48 ∧ Env T t ∧ AtS T t p n ∧
      NodeL T t (2 * p + st % 2) (es.length + 1) (es ++ [e]) ∧ t.getMem (BitVec.ofNat 64 (Tab.sa p + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt T t p (st + 1) (if st % 2 = 0 then newP (T.bt (2 * p)) (es ++ [e]) ds st else newP (T.bt (2 * p)) ds (es ++ [e]) st) ∧
      Same T (fun a => (Own T (2 * p + st % 2) a ∧ ¬ (Tab.sa (2 * p + st % 2) + 8 ≤ a ∧ a < Tab.sa (2 * p + st % 2) + 32)) ∨ (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32)) s t ∧ Keep T s t

/-- `m1_pair` at node `i` (not the root) with the pair `p` first, to `m1_put`. -/
def PairS (image : Image) (b : Word) (T : Tab) (c : Ctx) : Prop :=
  ∀ (s : MachineState) (i st n k x : Nat) (p : Nat × Nat) (q : List (Nat × Nat)) (l r : PSt), s.pc = ad b 56 → Env T s → T.Nd i → i < T.tip0 → AtS T s i n →
    IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
    EntsAt s (T.eb (2 * i)) l.es → EntsAt s (T.eb (2 * i + 1)) r.es → l.es.length ≤ T.room (2 * i) → r.es.length ≤ T.room (2 * i + 1) →
    p.1 < l.es.length → p.2 < r.es.length →
    Amt image s (askP c k x l r p) 101 fun t e _ m => m = 1 ∧ t.pc = ad b 63 ∧ Env T t ∧ AtS T t i n ∧ ERegs t e ∧ e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt T t i st q ∧
      Same T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s t ∧ Keep T s t

/-! ### Memory of other nodes -/

end Z

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

theorem Own.rangeZ (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : 0x110000 ≤ a ∧ a < srTabHi := by
  have h0 := hT.tip0.2
  rcases h with h | ⟨h, h1 | h1 | h1⟩
  · unfold Tab.sa at h; omega
  · have := hT.eb j h; omega
  · have := hT.lb j h; omega
  · have := hT.ub j h; omega

theorem own_scrZ (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : ¬ Scr T a ∧ a < MEMORY_BYTES := by
  have := Own.rangeZ hT hj h
  have := hT.F
  unfold Scr MEMORY_BYTES; omega

theorem NodeL.frameZ {s t : MachineState} {i rd : Nat} {es : List PEnt} (hi : T.Nd i) (hm : ∀ a, Own T i a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : NodeL T s i rd es) : NodeL T t i rd es := by
  have hr := h.room
  have he : ∀ j < es.length, ∀ z < 24, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)
  have hl : ∀ j < es.length, lw t (T.eb i) j = lw s (T.eb i) j := fun j hj => by unfold lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, fld f t (T.eb i) j = fld f s (T.eb i) j := fun f j hj => by unfold fld; rw [hl j hj]
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩)).trans h.cnt, hr, h.le, fun j hj => ?_, fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), fun j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · rw [hf _ j hj]; exact h.us j hj
  · obtain ⟨h1, h2⟩ := h.bk x hx
    refine ⟨(hm _ (Or.inr ⟨hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)).trans h1, ?_⟩
    have key : ∀ l : List Nat, (∀ j ∈ l, j < es.length) → Chain 32 s (T.eb i) l → Chain 32 t (T.eb i) l := by
      intro l; induction l with
      | nil => exact fun _ _ => trivial
      | cons j l ih => exact fun hl ⟨a, b⟩ => ⟨(hf _ j (hl j List.mem_cons_self)).trans a, ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b⟩
    refine key _ (fun j hj => ?_) h2
    have := List.mem_range.mp (List.mem_of_mem_filter hj)
    exact lt_of_lt_of_le this h.le

theorem Chain.frameZ {s t : MachineState} {f eb n : Nat} (hm : ∀ j < n, t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) :
    ∀ l : List Nat, (∀ j ∈ l, j < n) → Chain f s eb l → Chain f t eb l
  | [], _, _ => trivial
  | j :: l, hl, ⟨a, b⟩ => ⟨by rw [← a]; unfold fld lw; rw [hm j (hl j List.mem_cons_self)], Chain.frameZ hm l (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b⟩

/-- The waiting pairs: state words of `i`, and the entries of the child that holds the partners. -/
theorem WaitAt.frameZ {s t : MachineState} {i st : Nat} {q : List (Nat × Nat)} {nl nr : Nat} (h : WaitAt T s i st q) (hq : ∀ p ∈ q, p.1 < nl ∧ p.2 < nr)
    (h1 : ∀ a, Tab.sa i + 8 ≤ a → a < Tab.sa i + 32 → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h2 : ∀ j < nl, t.getMem (BitVec.ofNat 64 (T.eb (2 * i) + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i) + 24 * j + 16)))
    (h3 : ∀ j < nr, t.getMem (BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * j + 16))) : WaitAt T t i st q := by
  obtain ⟨e, ps, rfl, a, b, d⟩ := h
  refine ⟨e, ps, rfl, (h1 _ (by omega) (by omega)).trans a, (h1 _ (by omega) (by omega)).trans b, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
  · rw [h0] at d ⊢
    exact Chain.frameZ h2 ps (fun j hj => by simpa [h0] using (hq _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).1) d
  · rw [h0] at d ⊢
    exact Chain.frameZ h3 ps (fun j hj => by simpa [h0] using (hq _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).2) d

theorem Sub.reflZ (i : Nat) : Sub i i := ⟨0, by simp⟩
theorem Sub.upZ {i j e : Nat} (he : e < 2) (h : Sub (2 * i + e) j) : Sub i j := by
  obtain ⟨k, h⟩ := h
  exact ⟨k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, h]; omega⟩
theorem Sub.geZ {i j : Nat} (h : Sub i j) : i ≤ j := by obtain ⟨k, rfl⟩ := h; exact Nat.div_le_self _ _
/-- The two children have no node in common, and the node itself is not below its children. -/
theorem Sub.neZ {i j : Nat} (hi : 1 ≤ i) (h : Sub (2 * i) j) (h' : Sub (2 * i + 1) j) : False := by
  obtain ⟨k, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  rcases lt_trichotomy k m with hk | rfl | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [show k + d + 1 = k + (d + 1) by omega, pow_add, ← Nat.div_div_eq_div_mul, h] at h'
    have := Nat.div_le_self (2 * i) (2 ^ (d + 1)); omega
  · omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [show m + d + 1 = m + (d + 1) by omega, pow_add, ← Nat.div_div_eq_div_mul, h', pow_succ'] at h
    have : (2 * i + 1) / (2 * 2 ^ d) ≤ (2 * i + 1) / 2 := Nat.div_le_div_left (by have := Nat.one_le_two_pow (n := d); omega) (by decide)
    omega

/-- Entries of a subtree root. -/
theorem LazyAt.nodeZ {s : MachineState} {t : Tr} {i rd : Nat} {st : PSt} (h : LazyAt T s t i rd st) (hi : i ≠ 1) : NodeL T s i rd st.es := by
  cases t <;> cases st <;> first | exact h.elim | exact h.1 | exact h.1 hi

theorem Fits.ltZ {t : Tr} {i k x : Nat} (h : Fits T c t i k x) : i < 2 * T.tip0 := by
  cases t with
  | tip r => exact h.2.1
  | join b n l r => have := h.2.1; omega

theorem LazyAt.frameZ (hT : TabOK T) {s u : MachineState} : ∀ {t : Tr} {i rd k x : Nat} {st : PSt}, Fits T c t i k x → 1 ≤ i →
    (∀ j, Sub i j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) → LazyAt T s t i rd st → LazyAt T u t i rd st
  | .tip r, i, rd, k, x, .tip es, hF, hi, hm, ⟨h1, h2, h3⟩ => by
      have := hT.tip0.1
      have := hF.1
      exact ⟨h1.frameZ ⟨by omega, hF.2.1⟩ (hm i (Sub.reflZ i) hF.2.1), h2, h3⟩
  | .join b n tl tr, i, rd, k, x, .join es l r st q, hF, hi, hm, ⟨h1, h2, h3, h4, h5, h6, h7⟩ => by
      obtain ⟨_, f2, _, _, _, f6, f7⟩ := hF
      have g := hm i (Sub.reflZ i) (by omega)
      have n6 := h6.nodeZ (by omega)
      have n7 := h7.nodeZ (by omega)
      refine ⟨fun h => (h1 h).frameZ ⟨by omega, by omega⟩ g, (g _ (Or.inl ⟨by omega, by omega⟩)).trans h2, h3.frameZ h5 (fun a h h' => g a (Or.inl ⟨by omega, by omega⟩)) ?_ ?_, h4, h5, ?_, ?_⟩
      · exact fun j hj => hm (2 * i) (Sub.upZ (e := 0) (by omega) (Sub.reflZ _)) f6.ltZ _ (Or.inr ⟨⟨by omega, f6.ltZ⟩, Or.inl ⟨by omega, by have := n6.room; omega⟩⟩)
      · exact fun j hj => hm (2 * i + 1) (Sub.upZ (e := 1) (by omega) (Sub.reflZ _)) f7.ltZ _ (Or.inr ⟨⟨by omega, f7.ltZ⟩, Or.inl ⟨by omega, by have := n7.room; omega⟩⟩)
      · exact LazyAt.frameZ hT f6 (by omega) (fun j hj => hm j (Sub.upZ (e := 0) (by omega) hj)) h6
      · exact LazyAt.frameZ hT f7 (by omega) (fun j hj => hm j (Sub.upZ (e := 1) (by omega) hj)) h7
  | .tip _, _, _, _, _, .join .., _, _, _, h => h.elim
  | .join .., _, _, _, _, .tip _, _, _, _, h => h.elim

end Alias29.Images.FieldTree.Sr

end E1SrLazy

section E1SrLazyBlk

/-! # Tree search, part 4: the control blocks `m1_ask`, `m1_look`, `m1_tip` -/

namespace Alias29.Images.FieldTree.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp Alias29.Images.Startup
open Alias29.Images.Pk (allClob hashBufRange)
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree
open Alias29.Images.FieldTree (call_step)
open Alias29.Images.Pk (allClob)

set_option maxRecDepth 8000

abbrev l1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x8) (.c 5#64))
  let e1 : E := (.bin .add (.reg .x22) e0)
  ⟨⟨{ RegFile.init with r5 := e0, r24 := e1, r25 := (.ld e1) }, [], [.valid ⟨(some e1), 0#64⟩ 8]⟩, (.ite .geu (.reg .x8) (.reg .x20) (.c 0x104c#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem l1 : (symRun {} ((CODE_ms_search.drop 42).take 4) 0x1000#64 9) = some l1.res := by rfl
abbrev l2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 16#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r6 := e1 }, [], [.valid ⟨(some (.reg .x9)), 16#64⟩ 8]⟩, (.ite .geu (.reg .x25) e1 (.c 0x1118#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem l2 : (symRun {} ((CODE_ms_search.drop 46).take 2) 0x1000#64 9) = some l2.res := by rfl
abbrev l3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x24) (.c 24#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r7 := e1 }, [], [.valid ⟨(some (.reg .x24)), 24#64⟩ 8]⟩, (.ite .ne e1 (.c 0#64) (.c 0x1020#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem l3 : (symRun {} ((CODE_ms_search.drop 48).take 2) 0x1000#64 9) = some l3.res := by rfl
abbrev l4.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x24) (.c 8#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .and e1 (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := e2, r8 := (.bin .add (.bin .sll (.reg .x8) (.c 1#64)) e2), r9 := (.bin .add (.reg .x9) (.c 64#64)) }, [], [.valid ⟨(some (.reg .x24)), 8#64⟩ 8]⟩, (.c 0xfe0#64), .jump, 6, 6⟩
theorem l4 : (symRun {} ((CODE_ms_search.drop 50).take 6) 0x1000#64 9) = some l4.res := by rfl
abbrev l5.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .geu (.reg .x25) (.reg .x21) (.c 0x10dc#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem l5 : (symRun {} ((CODE_ms_search.drop 61).take 1) 0x1000#64 9) = some l5.res := by rfl

variable {image : Image} {b : Word} {T : Tab} {c : Ctx} {s : MachineState}

/-- Steps that change only the registers `cl` (none of `Env`) and no memory. -/
theorem Env.keepZ {t : MachineState} (h : Env T s) (hr : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x24, .x25] s t) (hm : ∀ a, t.getMem a = s.getMem a) : Env T t :=
  ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => (hm _).trans (h.tab d hd k hk), fun i h1 h2 => by
      obtain ⟨⟨a, b, c⟩, d, e, f⟩ := h.inp i h1 h2
      exact ⟨⟨(hm _).trans a, (hm _).trans b, (hm _).trans c⟩, (hm _).trans d, (hm _).trans e, (hm _).trans f⟩⟩

/-- `m1_ask`, first part: s8, s9, and the branch at a nonce node. -/
theorem ask_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 42) (hE : Env T s) {i n : Nat} (hi : i < 2 * T.tip0) (hA : AtN T s i)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = ad b (if T.tip0 ≤ i then 61 else 46) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e5 : s.getReg .x22 + s.getReg .x8 <<< ((5#64 : Word).toNat % 64) = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1]
    change _ + BitVec.ofNat 64 i <<< (5 : Nat) = _
    rw [bv_shl_ofNat_eq i 5 (by decide) (by omega), bv_ofNat_add]; unfold Tab.sa; congr 1; omega
  have a := symRun_reloc l1 rfl (CodeAt.sub hb.search 42 4 (by decide)) s hpc (by
    simp only [Result.obligs, l1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e5, BitVec.add_zero]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega))
  have r := SymState.regsPreserved (st := l1.res.st) (clob := [.x5, .x24, .x25]) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l1.res.st) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1, (r _ (by decide)).trans hA.2⟩, ?_, ?_⟩, r.mono (by decide), m⟩
  · rw [SymState.toState_pc]
    dsimp only [l1.res, E.eval, CmpOp.eval]
    refine pcT ?_ rfl rfl
    rw [hE.s4, hA.1, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5]
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5, hn]

/-- `m1_ask`, the limit of a join. -/
theorem cap_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 46) (hE : Env T s) {i n : Nat} (hi : T.Nd i) (hi' : i < T.tip0) (hA : AtS T s i n) (hn : n ≤ T.room i) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = ad b (if T.cap i ≤ n then 116 else 48) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e2 : s.getReg .x9 + 16#64 = BitVec.ofNat 64 (T.row i + 8 * 2) := by rw [hA.1.2]; exact bv_ofNat_add _ _
  obtain ⟨w2, _, w2''⟩ := hT.cap i hi
  have w := (rowW hT hE hi (k := 2) (by omega)).trans w2
  have a := symRun_reloc l2 rfl (CodeAt.sub hb.search 46 2 (by decide)) s hpc (by
    simp only [Result.obligs, l2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e2]
    exact rowOk hT hi (by omega))
  have r := SymState.regsPreserved (st := l2.res.st) (clob := [.x6]) rfl s (l2.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l2.res.st) rfl s (l2.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l2.res, E.eval, CmpOp.eval, BinOp.eval]
  refine pcT ?_ rfl rfl
  have : T.room i = 2 * T.cap i := if_pos hi'
  rw [e2, w, hA.2.2, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega

/-- `m1_tip`, the limit of a nonce node. -/
theorem tip_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 61) (hE : Env T s) {i n : Nat} (hA : AtS T s i n) (hn : n ≤ T.R) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = ad b (if T.R ≤ n then 116 else 62) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR := hT.R
  have a := symRun_reloc l5 rfl (CodeAt.sub hb.search 61 1 (by decide)) s hpc trivial
  have r := SymState.regsPreserved (st := l5.res.st) (clob := []) rfl s (l5.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l5.res.st) rfl s (l5.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l5.res, E.eval, CmpOp.eval]
  refine pcT ?_ rfl rfl
  rw [hE.s5, hA.2.2, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega

/-- `m1_look`: does a pair wait? -/
theorem look_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 48) (hE : Env T s) {i n h : Nat} (hi : i < 2 * T.tip0) (hA : AtS T s i n)
    (hw : s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 h) (hh : h < 2 ^ 64) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = ad b (if h = 0 then 50 else 56) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e2 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (Tab.sa i + 24) := by rw [hA.2.1]; exact bv_ofNat_add _ _
  have a := symRun_reloc l3 rfl (CodeAt.sub hb.search 48 2 (by decide)) s hpc (by
    simp only [Result.obligs, l3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e2]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega))
  have r := SymState.regsPreserved (st := l3.res.st) (clob := [.x7]) rfl s (l3.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l3.res.st) rfl s (l3.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l3.res, E.eval, CmpOp.eval, BinOp.eval]
  refine pcF ?_ rfl rfl
  rw [e2, hw, cN, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh]; rfl

/-- `m1_look`, the way down: left and right child in turn. -/
theorem down_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 50) (hE : Env T s) {i n st : Nat} (h1 : 1 ≤ i) (hi : i < T.tip0) (hA : AtS T s i n)
    (hw : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = ad b 42 ∧ Env T t ∧ AtN T t (2 * i + st % 2) ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e2 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [hA.2.1]; exact bv_ofNat_add _ _
  have a := symRun_reloc l4 rfl (CodeAt.sub hb.search 50 6 (by decide)) s hpc (by
    simp only [Result.obligs, l4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e2]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega))
  have r := SymState.regsPreserved (st := l4.res.st) (clob := [.x5, .x8, .x9]) rfl s (l4.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l4.res.st) rfl s (l4.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨?_, ?_⟩, r.mono (by decide), m⟩
  · rw [SymState.toState_pc]; exact bv_reloc_off b _ 0xfe0#64 _ rfl
  · simp only [SymState.toState_getReg, l4.res, RegFile.get, E.eval, BinOp.eval, e2, hw, hA.1.1]
    change BitVec.ofNat 64 i <<< (1 : Nat) + (BitVec.ofNat 64 st &&& 1#64) = _
    rw [bv_shl_ofNat_eq i 1 (by decide) (by omega), show BitVec.ofNat 64 st &&& 1#64 = BitVec.ofNat 64 (st % 2) from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega, bv_ofNat_add]
    congr 1; omega
  · simp only [SymState.toState_getReg, l4.res, RegFile.get, E.eval, BinOp.eval, hA.1.2]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
    unfold Tab.row
    rw [show (2 * i + st % 2).log2 = i.log2 + 1 from by rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega]
    congr 1

end Alias29.Images.FieldTree.Sr.Z

end E1SrLazyBlk


