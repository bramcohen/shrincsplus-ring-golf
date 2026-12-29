import HT3KeygenSimStep
import KeygenLeafBodyPrefix
import KeygenConvertedEarlier
import KeygenPrfPreservedEarlier
import LeafPrfBridge
import Top2752Retained

/-!
# The keygen leaf walk on every branch

Status: proves that the leaf subroutine of the 2,752 keygen image follows `Top.leaves sk` on every
answer branch, from its first instruction to its return, at its exact cost; not shown: the steps
before the call and after the return.

Definitions.
* `refreshCost g j`: `LeafAll.throughCost g` (PRF calls and conversion) at a group head
  (`j = 0`), else zero. `walkSteps n i`, `walkCycles n i`, `walkBlocks n i`: the sum over leaves
  `i, …, i+n-1` of the refresh cost and the leaf cost `cost g j` (`g = i / 12`, `j = i % 12`).
* `WalkCommon sk b s pre`: the link, stack, saved link and index of the entry state `b`, the seed
  of `sk`, and the triple of every leaf in `pre` at its slot.
* `WalkAt g j co s`: at a group head the PRF loop head of group `g`; inside a group the entry of
  leaf `j` with the coefficient table `X` and `co = coefsOf (digits g) X`.
* `WalkDone sk b t ls`: `WalkCommon` for `ls`, `ls.length = 412`, and the return to the link.

Statements.
* `refresh_run`: `Top.refresh` from `WalkAt`, ending at the leaf entry with its table
  (`LeafAll.through`, `converted_for`, and the frames of the PRF loop and the conversion).
* `leaf_run`: one leaf (`leafStep`), keeping `WalkCommon` with the new triple and the table.
* `walk_run`: `Top.walk sk n i co` from `WalkInv` at `i` with `i + n = 412`, ending in `WalkDone`
  at cost `walkSteps n i`, `walkCycles n i`, `walkBlocks n i`.
* `leaves_run`: `Top.leaves sk` from the subroutine entry (`TreeLeaf.start`, then `walk_run`).
* `walk_prices`: `7 + walkSteps 412 0 = 29215287`, `7 + walkCycles 412 0 = 87035316`,
  `walkBlocks 412 0 = 380723` (the leaf path price of `LeafAll.tree`).
-/

namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
open Signer.HT3Coeff (Table earlier_triple converted_for)
open Signer.HT3Marks (Triple)
open Alias29.Images.Tree (seed128)
set_option autoImplicit false

def refreshCost (g j : Nat) : ExecCost := if j = 0 then LeafAll.throughCost g else ⟨0, 0, 0, 0⟩

def walkSteps : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => (refreshCost (i / 12) (i % 12)).steps +
      ((cost (i / 12) (i % 12)).steps + walkSteps n (i + 1))

def walkCycles : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => (refreshCost (i / 12) (i % 12)).cycles +
      ((cost (i / 12) (i % 12)).cycles + walkCycles n (i + 1))

def walkBlocks : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => (refreshCost (i / 12) (i % 12)).blocks +
      ((cost (i / 12) (i % 12)).blocks + walkBlocks n (i + 1))

structure WalkCommon (sk : SecretKey) (b s : MachineState) (pre : List Top.Leaf) : Prop where
  link : s.getReg .x1 = b.getReg .x1
  stack : s.getReg .x2 = b.getReg .x2
  saved : s.getMem 0xb2000 = b.getMem 0xb2000
  index : s.getMem 0xb2008 = b.getMem 0xb2008
  key : TreeLeaf.Seed s (seed128 sk)
  done : ∀ f, f < pre.length → Triple s f ((Top.triples pre).getD f default)

abbrev WalkAt (g j : Nat) (co : List Nat) (s : MachineState) : Prop :=
  (j = 0 → TreeLeaf.Ready (LeafAll.prologue .keygen) s g) ∧
  (j ≠ 0 → ∃ X, LeafAll.Entry .keygen s g j ∧ Table s g X ∧ co = coefsOf (LeafAll.digits g) X)

structure WalkInv (sk : SecretKey) (b : MachineState) (i : Nat) (co : List Nat)
    (pre : List Top.Leaf) (s : MachineState) : Prop where
  common : WalkCommon sk b s pre
  ret : i = 412 → s.pc = b.getReg .x1 &&& ~~~1#64
  at_ : i < 412 → WalkAt (i / 12) (i % 12) co s

structure WalkDone (sk : SecretKey) (b t : MachineState) (ls : List Top.Leaf) : Prop where
  common : WalkCommon sk b t ls
  length : ls.length = 412
  pc : t.pc = b.getReg .x1 &&& ~~~1#64

private theorem triples_snoc_lt (pre : List Top.Leaf) (lf : Top.Leaf) {i : Nat}
    (hi : i < pre.length) :
    (Top.triples (pre ++ [lf])).getD i default = (Top.triples pre).getD i default := by
  unfold Top.triples
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.map_append,
    List.getElem?_append_left (by rw [List.length_map]; exact hi)]

private theorem triples_snoc_eq (pre : List Top.Leaf) (lf : Top.Leaf) :
    (Top.triples (pre ++ [lf])).getD pre.length default = Top.triple lf := by
  unfold Top.triples
  rw [List.getD_eq_getElem?_getD, List.map_append,
    List.getElem?_append_right (by rw [List.length_map])]
  simp

private theorem prf_keep {s u : MachineState} {g : Nat} (kept : TreeLeaf.Preserved s u g)
    (hg : g < 35) (a : Word) (ha : a.toNat < 0x2000 ∨ 0x4000 + 32 * 13 ≤ a.toNat) :
    u.getMem a = s.getMem a := by
  have c : TreeLeaf.calls g ≤ 13 := by unfold TreeLeaf.calls TreeLeaf.size; omega
  rcases ha with lo | hi
  · exact kept.frame a (.inl lo) (.inl (by omega))
  · exact kept.frame a (.inr (by omega)) (.inr (by omega))

private theorem leaf_low {f : Nat} (a : Word) (lo : a.toNat < 0x2000)
    (loop : LeafAll.OutsideLoop .keygen a) : LeafAll.OutsideLeaf .keygen f a :=
  ⟨loop, .inl (by omega)⟩

private theorem leaf_high {f : Nat} (hf : f < 412) (a : Word) (hi : 0x80000 + 72 * 412 ≤ a.toNat)
    (loop : LeafAll.OutsideLoop .keygen a) : LeafAll.OutsideLeaf .keygen f a :=
  ⟨loop, .inr (by omega)⟩

theorem refresh_run {sk : SecretKey} {b s : MachineState} {pre : List Top.Leaf} {g j : Nat}
    {co : List Nat} (hg : g < 35) (hj : j < LeafMark.size g) (len : pre.length = 12 * g + j)
    (c : WalkCommon sk b s pre) (at_ : WalkAt g j co s) :
    SimRun Image2752.image s (Top.refresh sk (12 * g + j) co) (refreshCost g j).steps
      (fun t co' k => WalkCommon sk b t pre ∧
        (∃ X, LeafAll.Entry .keygen t g j ∧ Table t g X ∧ co' = coefsOf (LeafAll.digits g) X) ∧
        k.steps = (refreshCost g j).steps ∧ k.cycles = (refreshCost g j).cycles ∧
        k.blocks = (refreshCost g j).blocks) := by
  have h12 : LeafMark.size g ≤ 12 := by unfold LeafMark.size; omega
  by_cases j0 : j = 0
  · subst j0
    have e1 : (12 * g + 0) % 12 = 0 := by omega
    have e2 : (12 * g + 0) / 12 = g := by omega
    rw [Top.refresh, if_pos e1, e2]
    show SimRun _ s (TreeLeaf.queries (seed128 sk) g >>= fun as =>
      pure (coefsOf (LeafAll.digits g) (joinAns as))) _ _
    have rc : refreshCost g 0 = LeafAll.throughCost g := if_pos rfl
    rw [rc]
    refine (SimRun.bind_flat (m₂ := 0) (LeafAll.through (m := .keygen) (at_.1 rfl) hg c.key)
      ?_).conseq
      (by omega) (fun _ _ _ h _ => h)
    rintro t as k ⟨u, q, kept, conv, rfl⟩ -
    refine (SimRun.of_steps_val _ (Steps.refl t)).conseq le_rfl ?_
    rintro t' a k' ⟨rfl, rfl, rfl⟩ -
    have cf := fun (a : Word) (ha : LeafPoly.OutsideCoeffs a) => conv.frame a ha
    refine ⟨⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩, ⟨joinAns as, conv.first, (converted_for q conv).1, rfl⟩,
      by simp [ExecCost.add], by simp [ExecCost.add], by simp [ExecCost.add]⟩
    · exact (conv.regs .x1 (by decide)).trans (kept.link.trans c.link)
    · exact (conv.regs .x2 (by decide)).trans (kept.stack.trans c.stack)
    · exact (cf 0xb2000 (by unfold LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers; decide)).trans
        ((prf_keep kept hg 0xb2000 (.inr (by decide))).trans c.saved)
    · exact (cf 0xb2008 (by unfold LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers; decide)).trans
        ((prf_keep kept hg 0xb2008 (.inr (by decide))).trans c.index)
    · exact (cf 16 (by unfold LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers; decide)).trans
        ((prf_keep kept hg 16 (.inl (by decide))).trans c.key.lo)
    · exact (cf 24 (by unfold LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers; decide)).trans
        ((prf_keep kept hg 24 (.inl (by decide))).trans c.key.hi)
    · intro f hf
      exact earlier_triple (earlier_triple (c.done f hf) kept.earlier (by omega) (by omega))
        conv.earlier (by omega) (by omega)
  · have e1 : ¬ (12 * g + j) % 12 = 0 := by omega
    rw [Top.refresh, if_neg e1]
    obtain ⟨X, e, tab, rfl⟩ := at_.2 j0
    have rc : refreshCost g j = ⟨0, 0, 0, 0⟩ := if_neg j0
    rw [rc]
    refine (SimRun.of_steps_val _ (Steps.refl s)).conseq le_rfl ?_
    rintro t a k ⟨rfl, rfl, rfl⟩ -
    exact ⟨c, ⟨X, e, tab, rfl⟩, rfl, rfl, rfl⟩

theorem Body.ports {s t : MachineState} {g j : Nat} {lf : Top.Leaf}
    (e : LeafAll.Entry .keygen s g j) (bd : Body s t g j lf) : Ports t :=
  ⟨(bd.regs _ (by decide)).trans e.ports.mode, (bd.regs _ (by decide)).trans e.ports.input,
    (bd.regs _ (by decide)).trans e.ports.len, (bd.regs _ (by decide)).trans e.ports.output,
    (bd.regs _ (by decide)).trans e.ports.radix⟩

theorem Body.table {s t : MachineState} {g j X : Nat} {lf : Top.Leaf}
    (bd : Body s t g j lf) (tab : Table s g X) : Table t g X := by
  refine ⟨(bd.frame 0x2008 ?_).trans tab.tree, ?_⟩
  · refine ⟨?_, .inl ?_⟩
    · unfold LeafAll.OutsideLoop LeafMark.Outside; decide
    · change 0x2008 < 0x80000 + 72*(12*g+j)
      omega
  have frame (p : Word) (lo : 0x5000 ≤ p.toNat) (hi : p.toNat < 0x6000) :
      t.getMem p = s.getMem p :=
    bd.frame p ⟨⟨⟨.inr (.inl (by omega)),fun _ => ⟨.inl (by omega),.inl (by omega)⟩⟩,
      .inl hi⟩,.inl (by omega)⟩
  intro i hi
  have := (LeafAll.digit_range g).2
  obtain ⟨c0,c1,c2⟩ := LeafPoly.coeff_offsets (i := i) (by omega)
  rw [← tab.coeff i hi,LeafPoly.words,LeafPoly.words,frame,frame,frame] <;> omega

theorem leaf_run {sk : SecretKey} {b s : MachineState} {pre : List Top.Leaf} {g j X : Nat}
    (hj : j < LeafMark.size g) (len : pre.length = 12 * g + j)
    (c : WalkCommon sk b s pre) (e : LeafAll.Entry .keygen s g j) (tab : Table s g X) :
    SimRun Image2752.image s (Top.leafMarks (12 * g + j) (coefsOf (LeafAll.digits g) X))
      (cost g j).steps (fun t lf k => WalkCommon sk b t (pre ++ [lf]) ∧ Body s t g j lf ∧
        Table t g X ∧ k = cost g j) := by
  have bound : 12 * g + j < 412 := by unfold LeafMark.size at hj; omega
  refine (leafStep e hj tab).conseq le_rfl ?_
  rintro t lf k ⟨bd, rfl⟩ -
  have low (a : Word) (lo : a.toNat < 0x2000) (loop : LeafAll.OutsideLoop .keygen a) :
      t.getMem a = s.getMem a := bd.frame a (leaf_low a lo loop)
  have high (a : Word) (hi : 0x80000 + 72 * 412 ≤ a.toNat) (loop : LeafAll.OutsideLoop .keygen a) :
      t.getMem a = s.getMem a := bd.frame a (leaf_high bound a hi loop)
  have pre' := Body.prefix (ts := fun f => (Top.triples (pre ++ [lf])).getD f default) bd bound
    (fun i hi => by
      show Triple s i ((Top.triples (pre ++ [lf])).getD i default)
      rw [triples_snoc_lt pre lf (by omega)]; exact c.done i (by omega))
    (by
      show (Top.triples (pre ++ [lf])).getD (12 * g + j) default = Top.triple lf
      rw [← len]; exact triples_snoc_eq pre lf)
  refine ⟨⟨(bd.regs .x1 (by decide)).trans c.link, (bd.regs .x2 (by decide)).trans c.stack,
    (high 0xb2000 (by decide) (by unfold LeafAll.OutsideLoop LeafMark.Outside; decide)).trans
      c.saved,
    (high 0xb2008 (by decide) (by unfold LeafAll.OutsideLoop LeafMark.Outside; decide)).trans
      c.index,
    ⟨(low 16 (by decide) (by unfold LeafAll.OutsideLoop LeafMark.Outside; decide)).trans c.key.lo,
      (low 24 (by decide) (by unfold LeafAll.OutsideLoop LeafMark.Outside; decide)).trans
        c.key.hi⟩,
    fun f hf => pre' f (by simp only [List.length_append, List.length_singleton] at hf; omega)⟩,
    bd, bd.table tab, rfl⟩

/-- The walk invariant after leaf `j` of group `g`. -/
theorem after_leaf {sk : SecretKey} {b s t : MachineState} {pre : List Top.Leaf} {g j X : Nat}
    {lf : Top.Leaf} (hj : j < LeafMark.size g)
    (c : WalkCommon sk b t (pre ++ [lf])) (e : LeafAll.Entry .keygen s g j)
    (bd : Body s t g j lf) (tab : Table t g X) :
    WalkInv sk b (12 * g + j + 1) (coefsOf (LeafAll.digits g) X) (pre ++ [lf]) t := by
  have h12 : LeafMark.size g ≤ 12 := by unfold LeafMark.size; omega
  have link : s.getReg .x1 = b.getReg .x1 := (bd.regs .x1 (by decide)).symm.trans c.link
  refine ⟨c, fun h => ?_, fun h => ?_⟩
  · have g34 : g = 34 := by unfold LeafMark.size at hj; omega
    subst g34
    rw [bd.pc, LeafMark.nextPC, if_neg (show ¬ (j + 1 < LeafMark.size 34) by rw [short_size]; omega),
      if_neg (show ¬ (34 < 34) by omega), link]
  · by_cases more : j + 1 < LeafMark.size g
    · rw [show (12 * g + j + 1) / 12 = g by omega, show (12 * g + j + 1) % 12 = j + 1 by omega]
      refine ⟨fun h0 => absurd h0 (by omega), fun _ => ⟨X, ?_, tab, rfl⟩⟩
      exact ⟨by rw [bd.pc, LeafMark.nextPC, if_pos more], Body.ports e bd,
        (bd.regs _ (by decide)).trans e.top, bd.dst, bd.leaf, (bd.regs _ (by decide)).trans e.count,
        bd.offset⟩
    · have g34 : g < 34 := by
        by_contra hn
        have : g = 34 := by omega
        subst this
        rw [short_size] at hj more
        omega
      have full := full_size g34
      have last : j + 1 = 12 := by omega
      rw [show (12 * g + j + 1) / 12 = g + 1 by omega, show (12 * g + j + 1) % 12 = 0 by omega]
      refine ⟨fun _ => ?_, fun h0 => absurd rfl h0⟩
      have p := Body.ports e bd
      refine ⟨?_, ?_, ?_, p.mode, p.input, p.len, p.radix, tab.tree⟩
      · rw [bd.pc, LeafMark.nextPC, if_neg more, if_pos g34] <;> rfl
      · rw [bd.dst, show 12 * g + j + 1 = 12 * (g + 1) by omega] <;> rfl
      · rw [bd.leaf, show 12 * g + j + 1 = 12 * (g + 1) by omega] <;> rfl

theorem walk_run (sk : SecretKey) (b : MachineState) : ∀ (n i : Nat) (co : List Nat)
    (pre : List Top.Leaf) (s : MachineState), i + n = 412 → pre.length = i →
    WalkInv sk b i co pre s →
    SimRun Image2752.image s (Top.walk sk n i co) (walkSteps n i)
      (fun t ms k => WalkDone sk b t (pre ++ ms) ∧ k.steps = walkSteps n i ∧
        k.cycles = walkCycles n i ∧ k.blocks = walkBlocks n i) := by
  intro n
  induction n with
  | zero =>
    intro i co pre s sum len inv
    have i412 : i = 412 := by omega
    rw [Top.walk]
    refine (SimRun.of_steps_val [] (Steps.refl s)).conseq (Nat.zero_le _) ?_
    rintro t a k ⟨rfl, rfl, rfl⟩ -
    refine ⟨⟨by simpa using inv.common, by simp [len, i412], inv.ret i412⟩, ?_, ?_, ?_⟩ <;>
      simp [walkSteps, walkCycles, walkBlocks]
  | succ n ih =>
    intro i co pre s sum len inv
    have lt : i < 412 := by omega
    obtain ⟨g, j, rfl, hj12⟩ : ∃ g j, i = 12 * g + j ∧ j < 12 := ⟨i / 12, i % 12, by omega, by omega⟩
    have eg : (12 * g + j) / 12 = g := by omega
    have ej : (12 * g + j) % 12 = j := by omega
    have at_ := inv.at_ lt
    rw [eg, ej] at at_
    have hg : g < 35 := by omega
    have hj : j < LeafMark.size g := by unfold LeafMark.size; omega
    rw [Top.walk]
    refine SimRun.conseq (m₁ := (refreshCost g j).steps + ((cost g j).steps +
      (walkSteps n (12 * g + j + 1) + 0))) ?_ (by simp only [walkSteps, eg, ej] <;> omega)
      (fun _ _ _ h _ => h)
    refine SimRun.bind_flat (refresh_run hg hj len inv.common at_) ?_
    rintro s1 co' k1 ⟨c1, ⟨X, e1, tab1, rfl⟩, k1s, k1c, k1b⟩ -
    refine SimRun.bind_flat (leaf_run hj len c1 e1 tab1) ?_
    rintro t lf k2 ⟨c2, bd, tab2, rfl⟩ -
    refine SimRun.bind_flat (ih (12 * g + j + 1) _ (pre ++ [lf]) t (by omega) (by simp [len])
      (after_leaf hj c2 e1 bd tab2)) ?_
    rintro u ms k3 ⟨dn, k3s, k3c, k3b⟩ -
    refine (SimRun.of_steps_val (lf :: ms) (Steps.refl u)).conseq le_rfl ?_
    rintro v a k4 ⟨rfl, rfl, rfl⟩ -
    refine ⟨by simpa using dn, ?_, ?_, ?_⟩ <;>
      simp only [ExecCost.add, walkSteps, walkCycles, walkBlocks, eg, ej] <;> omega

theorem leaves_run {sk : SecretKey} {s : MachineState} (pc : s.pc = LeafAll.prologue .keygen)
    (index : s.getReg .x11 = 0) (key : TreeLeaf.Seed s (seed128 sk)) :
    SimRun Image2752.image s (Top.leaves sk) (7 + walkSteps 412 0) (fun t ls k =>
      WalkDone sk s t ls ∧ k.steps = 7 + walkSteps 412 0 ∧ k.cycles = 7 + walkCycles 412 0 ∧
        k.blocks = walkBlocks 412 0) := by
  obtain ⟨u, setup, ready, regs, mem⟩ := TreeLeaf.start (LeafAll.prf_at .keygen) pc index
  have c : WalkCommon sk s u [] :=
    ⟨regs .x1 (by decide), regs .x2 (by decide), mem _ (by decide), mem _ (by decide),
      ⟨(mem _ (by decide)).trans key.lo, (mem _ (by decide)).trans key.hi⟩,
      fun f hf => absurd hf (by simp)⟩
  have inv : WalkInv sk s 0 [] [] u :=
    ⟨c, fun h => absurd h (by decide), fun _ => ⟨fun _ => ready, fun h => absurd (by decide) h⟩⟩
  refine (SimRun.steps_then setup (walk_run sk s 412 0 [] [] u rfl rfl inv)).conseq le_rfl ?_
  rintro t ls k ⟨k', ⟨dn, ks, kc, kb⟩, -, rfl⟩ -
  refine ⟨by simpa using dn, ?_, ?_, ?_⟩ <;> simp only [ExecCost.add] <;> omega

theorem walk_prices :
    7 + walkSteps 412 0 = 29215287 ∧ 7 + walkCycles 412 0 = 87035316 ∧
      walkBlocks 412 0 = 380723 := by
  decide +kernel

#print axioms refresh_run
#print axioms leaf_run
#print axioms after_leaf
#print axioms walk_run
#print axioms leaves_run
#print axioms walk_prices

end Alias29.U2752.Keygen.LeafSim
