import SignLogPathCalls2752
import SignLogA5Groups2752
import ReaderPaidTrace2752
import ReaderFocusedPrepared2752
import R3uCalls2752
import SignLogTraceReplay2752

/-! Paid upper cylinders (`startsPaid`, `paidHit`, `showsOpp`, `replayed_hit`,
`paid_common`, `paid_separate`, `paid_covers`) and unified `paidFocusedCalls`
exporting unconditional `Reader.ft`, `Reader.fs`, `Reader.fb`, and `Reader.fo`
on one shared `Calls D` (`1.1.1.5..8`).
See Carbon3ReaderRisks23.md §2.2 and §3.2 Steps 3.2–3.3. -/
noncomputable section
namespace Uniform2752.Reader.PaidCylinder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Shortage (Ans)

open Alias29.U2752 (legacy2752)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Attached (Layer lower resultPC)
open Alias29.U2752.Signer.Scan.Attached.Route (Picked row cursor depth)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (parent parentDigit)
open Alias29.U2752.SignerLog (image)
open Alias29.U2752.SignerLog.Scan.TargetStages
  (stop successPC missPC readTarget rowIndex)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue
  (Prefix TracePrefix Endpoint TreePath treeRun replay glue glue_left glue_right end_unique)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
  (Paid Launch Entry TaggedLeaf Builder Shared SeekEntry CallSide)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open Alias29.U2752.LogHeap.Logical (Inputs Heap H₀ shape_zero links_zero)
open Alias29.U2752.LogHeap.Logical.Traverse
  (FinishRun Won ValidTag judgeIndex treeNumber zeroArchive PaidRow heapPaid
   entry_callbackPaid togetherPaid cut_avoids_result)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Reuse.Mask (layoutDeep UpperFacts OwnerFacts)
open Uniform2752.Reuse.Mask.LogRows
  (Calls Cylinders Paid Tri Opp Cell leaves fullBlock taggedInputs
   paidVisit PaidVisits SeparateVisits Ut₀ Us₀ Ub₀ Uo₀
   recordedTop recordedSuffix recordedBranch extend_zero tagged_source tree_at_row)
open Uniform2752.GiveUp.LogRows (addr digit upperDigits)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (index)
open Uniform2752.Reader.Prep.Measure.Owner (prefix_unique prefix_drop)
open Uniform2752.Reader.FocusedOwner (E focusedCalls focusedOwnerFacts)
open Short2755.Primary.RootGame.FitsCert (Tail Branch)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3600000

/-! ### 1. Definitions (`PaidCell`, `seenMap`, `showsOpp`, `startsPaid`, `paidHit`) -/

abbrev PaidCell (D : Finset Query) (p : Place) (l : Layer) :=
  Cell D (addr (index (layerNumber l)).val p)

def seenMap (D : Finset Query) (p : Place) (l : Layer)
    (h : Hash) (qs : List Query) (j : PaidCell D p l) : Option Ans :=
  if j.val.val ∈ qs then some (h j.val.val) else none

theorem matches_seenMap {D : Finset Query} {p : Place} {l : Layer}
    (h : Hash) (qs : List Query) (v : PaidCell D p l → Ans) :
    Cylinders.matchesBlock (seenMap D p l h qs) v ↔
      ∀ j : PaidCell D p l, j.val.val ∈ qs → v j = h j.val.val := by
  constructor
  · intro matches j hj
    exact matches j _ (by simp [seenMap,hj])
  · intro agrees j a present
    by_cases hj : j.val.val ∈ qs
    · rw [seenMap, if_pos hj] at present
      exact (agrees j hj).trans (Option.some.inj present)
    · simp [seenMap,hj] at present

def showsOpp (l : Layer) (z : MachineState) (b : Opp (layerNumber l).val) : Prop :=
  ∀ (y : Place) (i : Fin (leaves (layerNumber l).val)),
    row y l = i.val → ∀ a, Picked y l a z →
      (b i).val = Lower.label (lower l) i.val a z

def startsPaid (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val)) (h : Hash) (a : MachineState) : Prop :=
  let I := taggedInputs (layerNumber l) p t
  ∃ (x : Paid) (d w u o v : MachineState) (y : ℕ) (bs : List Query),
    Launch x d w ∧ Entry x d w l y u o ∧ h = x.h ∧
    addr (rowIndex l).val x.p = addr (rowIndex l).val p ∧
    readTarget o = c.val ∧ TaggedLeaf x.h l o t ∧
    Builder x.h l o v bs ∧ Shared l I v ∧ SeekEntry l I o v a

def paidHit {D : Finset Query} (p : Place) (l : Layer)
    (t : Tri (layerNumber l).val) (c : Fin (newCT (layerNumber l).succ.val))
    (r : PaidCell D p l → Option Ans) (b : Opp (layerNumber l).val) : Prop :=
  ∃ h a G qs z, startsPaid p l t c h a ∧
    FinishRun l (taggedInputs (layerNumber l) p t) h H₀ a (some G) qs z ∧
    (∀ q ∈ qs, ∃ j : PaidCell D p l, j.val.val = q) ∧
    r = seenMap D p l h qs ∧ showsOpp l z b

/-! ### 2. Helpers: `showsOpp`, `CallSide`, and `PaidCell` lift -/

private theorem index_eq_rowIndex (l : Layer) :
    (index (layerNumber l)).val = (rowIndex l).val := by
  cases l <;> rfl

private theorem judgeIndex_eq_rowIndex (l : Layer) :
    judgeIndex l = (rowIndex l).val := by
  cases l <;> rfl

private theorem treeNumber_eq_of_same {p y : Place} {l : Layer}
    (same : addr (rowIndex l).val y = addr (rowIndex l).val p) :
    treeNumber y l = treeNumber p l := by
  cases l with
  | ht2 =>
    have e := Alias29.U2752.MaskClasses.Addr.top.inj same
    exact congrArg Fin.val e
  | ht1 =>
    have e := Alias29.U2752.MaskClasses.Addr.suffix.inj same
    have e1 := congrArg (fun z => z.1.val) e
    have e2 := congrArg (fun z => z.2.val) e
    simp only [treeNumber, e1, e2]
  | ht0 =>
    have e := Alias29.U2752.MaskClasses.Addr.branch.inj same
    have e1 := congrArg (fun z => z.1.val) e
    have e2 := congrArg (fun z => z.2.1.val) e
    have e3 := congrArg (fun z => z.2.2.val) e
    simp only [treeNumber, e1, e2, e3]

private theorem digit_eq_of_same {p y : Place} {l : Layer}
    (same : addr (rowIndex l).val y = addr (rowIndex l).val p) :
    digit y (parentDigit l) = digit p (parentDigit l) := by
  cases l with
  | ht2 =>
    have e := Alias29.U2752.MaskClasses.Addr.top.inj same
    exact congrArg Fin.val e
  | ht1 =>
    have e := Alias29.U2752.MaskClasses.Addr.suffix.inj same
    exact congrArg (fun z => z.1.val) e
  | ht0 =>
    have e := Alias29.U2752.MaskClasses.Addr.branch.inj same
    exact congrArg (fun z => z.1.val) e

private theorem cursor_eq_of_same {p y : Place} {l : Layer}
    (same : addr (rowIndex l).val y = addr (rowIndex l).val p) :
    cursor y l = cursor p l := by
  cases l <;> rfl

private theorem callSide_of_same {p : Place} {l : Layer}
    {x₁ x₂ : Paid} {d₁ w₁ u₁ o₁ d₂ w₂ u₂ o₂ : MachineState} {y₁ y₂ c : ℕ}
    (e₁ : Entry x₁ d₁ w₁ l y₁ u₁ o₁) (e₂ : Entry x₂ d₂ w₂ l y₂ u₂ o₂)
    (s₁ : addr (rowIndex l).val x₁.p = addr (rowIndex l).val p)
    (s₂ : addr (rowIndex l).val x₂.p = addr (rowIndex l).val p)
    (c₁ : readTarget o₁ = c) (c₂ : readTarget o₂ = c) :
    CallSide l o₁ o₂ := by
  refine ⟨?_, ?_, ?_, e₁.req.pad.trans e₂.req.pad.symm, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [e₁.callbackDigit (fun _ _ => rfl), e₂.callbackDigit (fun _ _ => rfl),
      digit_eq_of_same s₁, digit_eq_of_same s₂]
  · apply BitVec.eq_of_toNat_eq
    rw [e₁.callbackUpper (fun _ _ => rfl), e₂.callbackUpper (fun _ _ => rfl)]
    have h1 := tree_at_row (l := l) s₁
    have h2 := tree_at_row (l := l) s₂
    have hp : parentDigit l = (layerNumber l).castSucc := by cases l <;> rfl
    rw [hp, h1, h2]
  · apply BitVec.eq_of_toNat_eq
    exact c₁.trans c₂.symm
  · rw [e₁.req.cursor, e₂.req.cursor, cursor_eq_of_same s₁, cursor_eq_of_same s₂]

private def placeAt : (l : Layer) → Fin (leaves (layerNumber l).val) → Place
  | .ht2, i => (⟨0, by decide⟩, ⟨0, by decide⟩, i, ⟨0, by decide⟩)
  | .ht1, i => (⟨0, by decide⟩, i, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | .ht0, i => (i, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)

private theorem row_placeAt (l : Layer) (i : Fin (leaves (layerNumber l).val)) :
    row (placeAt l i) l = i.val := by
  cases l <;> rfl

private theorem depth_eq_of_row {p y : Place} {l : Layer} (hr : row y l = row p l) :
    depth y l = depth p l := by
  unfold depth
  rw [hr]

private theorem trail_pairs_eq {l : Lower.Layer} {r : ℕ} {s : MachineState}
    {a b : Lower.Pairs}
    (ta : Lower.Trail l r a s) (tb : Lower.Trail l r b s)
    (top : a (Lower.depth l r) = b (Lower.depth l r)) :
    ∀ k, k ≤ Lower.depth l r → a (Lower.depth l r - k) = b (Lower.depth l r - k)
  | 0, _ => by simpa using top
  | k + 1, hk => by
    have ih := trail_pairs_eq ta tb top k (by omega)
    have hlt : Lower.depth l r - (k + 1) < Lower.depth l r := by omega
    have hstep : Lower.depth l r - (k + 1) + 1 = Lower.depth l r - k := by omega
    rw [← ta.next _ hlt, ← tb.next _ hlt, hstep]
    unfold Lower.chosen
    rw [ih]

private theorem picked_label_eq {l : Layer} {y p : Place} {z : MachineState}
    {a b : Lower.Pairs} (hr : row y l = row p l)
    (py : Picked y l a z) (pp : Picked p l b z) :
    Lower.label (lower l) (row y l) a z = Lower.label (lower l) (row p l) b z := by
  have hd : depth y l = depth p l := depth_eq_of_row hr
  have htop : a (Lower.depth (lower l) (row p l)) = b (Lower.depth (lower l) (row p l)) := by
    apply Prod.ext
    · exact (py.left.symm.trans pp.left).symm ▸ (by rw [← hd]; exact py.left.symm.trans pp.left)
    · exact (py.right.symm.trans pp.right).symm ▸ (by rw [← hd]; exact py.right.symm.trans pp.right)
  have ta : Lower.Trail (lower l) (row p l) a z := hr ▸ py.trail
  have h0 := trail_pairs_eq ta pp.trail htop (Lower.depth (lower l) (row p l)) le_rfl
  rw [Nat.sub_self] at h0
  rw [hr]
  unfold Lower.label Lower.sibling
  rw [h0]

private theorem label_lt_2_128 (l : Lower.Layer) (r : ℕ) (a : Lower.Pairs) (z : MachineState) :
    Lower.label l r a z < 2 ^ 128 := by
  unfold Lower.label Lower.value
  have h1 := (z.getMem (Lower.sibling l r 0 a)).isLt
  have h2 := (z.getMem (Lower.sibling l r 0 a + 8)).isLt
  omega

private theorem exists_showsOpp {l : Layer} {I : Inputs} {G : Heap} {z : MachineState}
    (won : Won l I G z) :
    ∃ b : Opp (layerNumber l).val, showsOpp l z b := by
  let b : Opp (layerNumber l).val := fun i =>
    let pairs := (won.shared won (placeAt l i)).choose
    ⟨Lower.label (lower l) i.val pairs z, label_lt_2_128 (lower l) i.val pairs z⟩
  refine ⟨b, ?_⟩
  intro y i hr a pick
  have spec := (won.shared won (placeAt l i)).choose_spec
  have hr' : row y l = row (placeAt l i) l := hr.trans (row_placeAt l i).symm
  have heq := picked_label_eq hr' pick spec.1
  rw [hr, row_placeAt] at heq
  exact heq.symm

def PaidTerminalNode {D : Finset Query} (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val)) (r : PaidCell D p l → Option Ans)
    (b : Opp (layerNumber l).val) (i : Fin (leaves (layerNumber l).val)) (node : BitVec 129) : Prop :=
  ∃ h a G qs z, startsPaid p l t c h a ∧
    FinishRun l (taggedInputs (layerNumber l) p t) h H₀ a (some G) qs z ∧
    (∀ q ∈ qs, ∃ j : PaidCell D p l, j.val.val = q) ∧ r = seenMap D p l h qs ∧ showsOpp l z b ∧
    ∃ pairs, Picked (placeAt l i) l pairs z ∧
      let ptr := Lower.chosen (lower l) i.val 0 pairs
      node = BitVec.ofNat 129 (HT3.value (z.getMem ptr) (z.getMem (ptr + 8)))

theorem paidHit_terminalNode {D : Finset Query} {p : Place} {l : Layer}
    {t : Tri (layerNumber l).val} {c : Fin (newCT (layerNumber l).succ.val)}
    {r : PaidCell D p l → Option Ans} {b : Opp (layerNumber l).val}
    (hit : paidHit p l t c r b) (i : Fin (leaves (layerNumber l).val)) :
    ∃ node, PaidTerminalNode p l t c r b i node := by
  obtain ⟨h,a,G,qs,z,start,run,covers,record,opp⟩ := hit
  have won : Won l (taggedInputs (layerNumber l) p t) G z := run.result.1
  obtain ⟨pairs,picked,_,_⟩ := won.shared won (placeAt l i)
  exact ⟨_,h,a,G,qs,z,start,run,covers,record,opp,pairs,picked,rfl⟩

private theorem showsOpp_unique {l : Layer} {I : Inputs} {G : Heap} {z₁ z₂ : MachineState}
    {b₁ b₂ : Opp (layerNumber l).val}
    (w₁ : Won l I G z₁) (w₂ : Won l I G z₂)
    (s₁ : showsOpp l z₁ b₁) (s₂ : showsOpp l z₂ b₂) : b₁ = b₂ := by
  funext i
  obtain ⟨pairs, p₁, p₂, same⟩ := w₁.shared w₂ (placeAt l i)
  apply Fin.ext
  rw [s₁ (placeAt l i) i (row_placeAt l i) pairs p₁,
    s₂ (placeAt l i) i (row_placeAt l i) pairs p₂]
  have hlo := same.lo
  have hhi := same.hi
  rw [row_placeAt] at hlo hhi
  unfold Lower.label
  rw [hlo, hhi]

private theorem taggedInputs_tree (p : Place) (l : Layer) (t : Tri (layerNumber l).val) :
    (taggedInputs (layerNumber l) p t).tree.toNat = treeNumber p l := by
  change (BitVec.ofNat 64 (upperDigits p (layerNumber l).castSucc)).toNat = treeNumber p l
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Uniform2752.GiveUp.LogRows.upper_bound p _)]
  cases l <;> rfl

private theorem taggedInputs_bit {l : Layer} {p : Place} {t : Tri (layerNumber l).val}
    {f : ℕ} (hf : f < Alias29.U2752.LogHeap.Logical.leaves l)
    {k : ℕ} (hk : k ∈ [2, 5, 8]) :
    ((taggedInputs (layerNumber l) p t).triple f k).toNat < 2 := by
  have len : Alias29.U2752.LogHeap.Logical.leaves l = leaves (layerNumber l).val := by
    cases l <;> rfl
  have hlt : f < leaves (layerNumber l).val := len ▸ hf
  change (Uniform2752.Reuse.Mask.LogRows.taggedWord t f k).toNat < 2
  unfold Uniform2752.Reuse.Mask.LogRows.taggedWord
  rw [dif_pos hlt, BitVec.toNat_ofNat]
  have hmod : k % 3 = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> decide
  rw [hmod]
  have hbound := (t ⟨f, hlt⟩ ⟨k / 3 % 3, Nat.mod_lt _ (by decide)⟩).isLt
  have hdiv : (t ⟨f, hlt⟩ ⟨k / 3 % 3, Nat.mod_lt _ (by decide)⟩).val / 2 ^ (64 * 2) < 2 := by
    omega
  exact (Nat.mod_le _ _).trans_lt hdiv

private theorem paidCell_of_paidRow {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    {p y : Place} {l : Layer}
    (same : addr (rowIndex l).val y = addr (rowIndex l).val p)
    {q : Query} (hq : PaidRow y l q) :
    ∃ j : PaidCell D p l, j.val.val = q := by
  have hmem : q ∈ D := hb (_root_.Alias29.U2754.Images.Bank.included hq.1)
  have hrow : row2752 q = some (addr (index (layerNumber l)).val p) := by
    rw [hq.2, judgeIndex_eq_rowIndex, index_eq_rowIndex, same]
  exact ⟨⟨⟨q, hmem⟩, hrow⟩, rfl⟩

/-! ### 3. `replayed_hit` (3B.1) -/

private theorem build_inputs_of_won {p : Place} {l : Layer} {t : Tri (layerNumber l).val}
    {h : Hash} {a z : MachineState}
    {G : Heap} {qs : List Query}
    {x : Paid} {d w u o v : MachineState} {y : ℕ}
    (entry : Entry x d w l y u o)
    (ready : SeekEntry l (taggedInputs (layerNumber l) p t) o v a)
    (run : FinishRun l (taggedInputs (layerNumber l) p t) h H₀ a (some G) qs z) :
    ∃ pairs, Attached.Inputs l (row x.p l) (cursor x.p l) pairs z ∧
      Picked x.p l pairs z := by
  have won : Won l (taggedInputs (layerNumber l) p t) G z := run.result.1
  obtain ⟨pairs, pick, _, _⟩ := won.shared won x.p
  have fr : Attached.Route.LowerCall.Preserved o z := ready.frame.trans run.frame
  have saved := entry.req.toSaved.move (fr.frame _root_.Alias29.U2752.SignerLog.Scan.Offers.extra_safe) won.base
  have cur : z.getMem 0x1908 = HT3.dst (cursor x.p l) :=
    (fr 0x1908 (by unfold Attached.Route.LowerCall.Safe; decide)).trans entry.req.cursor
  exact ⟨pairs, pick.inputs saved cur, pick⟩

theorem replayed_hit (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    {h g : Hash} {a z z' : MachineState} {G : Heap} {tag : Option Heap} {qs rs : List Query}
    (start : startsPaid p l t c h a)
    (hit : FinishRun l (taggedInputs (layerNumber l) p t) h H₀ a (some G) qs z)
    (next : FinishRun l (taggedInputs (layerNumber l) p t) g H₀ a tag rs z')
    (agree : ∀ q ∈ qs, g q = h q) :
    z = z' ∧ qs = rs ∧ tag ≠ none := by
  obtain ⟨x, d, w, u, o, v, y, bs, launch, entry, rfl, same, carry, tleaf, build, sh, ready⟩ :=
    start
  obtain ⟨n, preH, trH, _⟩ := hit.path
  obtain ⟨m, preG, trG, _⟩ := next.path
  obtain ⟨pre1, tr1⟩ := replay preH trH agree
  obtain ⟨pairs, args1, _⟩ := build_inputs_of_won entry ready hit
  obtain ⟨zEnd, j, tree1, _, _, avoids1⟩ :=
    cut_avoids_result g args1 hit.result.1.pc hit.result.1.one
  have end1 : Endpoint image (stop l) zEnd := Or.inl (Or.inl tree1.pc)
  have hneNone : tag ≠ none := by
    intro htag
    subst htag
    obtain ⟨pc0, zero0, _⟩ := next.result
    obtain ⟨zMiss, preMiss, miss⟩ := extend_zero preG pc0 zero0
    have end2 : Endpoint image (stop l) zMiss := Or.inl (Or.inr (Or.inl miss))
    exact (by
      have f1 := (pre1.trans tree1.path).finish end1 (le_max_left (n + j) (m + 4))
      have f2 := preMiss.finish end2 (le_max_right (n + j) (m + 4))
      have heq := congrArg Prod.fst (f1.symm.trans f2)
      have hpc := tree1.pc.symm.trans ((congrArg MachineState.pc heq).trans miss)
      cases l <;> exact absurd hpc (by decide))
  cases htag : tag with
  | none => exact absurd htag hneNone
  | some G' =>
    subst htag
    have pc2 : z'.pc = resultPC l := next.result.1.pc
    have hnm : n = m := by
      rcases Nat.lt_trichotomy n m with hlt | heq | hgt
      · exfalso
        have hle : m ≤ n + j := by
          by_contra hgt'
          have h1 := (pre1.trans tree1.path).finish end1 (Nat.le_of_not_ge hgt')
          have h2 := congrArg Prod.snd (preG 0)
          rw [Nat.zero_add] at h2
          rw [h1] at h2
          dsimp only at h2
          omega
        obtain ⟨b, preB, hneB⟩ := avoids1 (m - n) (by omega) (by omega)
        have preAll : Prefix image g (stop l) a b m := by
          have := pre1.trans preB
          rwa [show n + (m - n) = m by omega] at this
        have hbz := prefix_unique preAll preG
        exact hneB (hbz ▸ pc2)
      · exact heq
      · exfalso
        obtain ⟨pairs2, args2, _⟩ := build_inputs_of_won entry ready next
        obtain ⟨zEnd2, j2, tree2, _, _, avoids2⟩ :=
          cut_avoids_result g args2 next.result.1.pc next.result.1.one
        have end2 : Endpoint image (stop l) zEnd2 := Or.inl (Or.inl tree2.pc)
        have hle : n ≤ m + j2 := by
          by_contra hgt'
          have h1 := (preG.trans tree2.path).finish end2 (Nat.le_of_not_ge hgt')
          have h2 := congrArg Prod.snd (pre1 0)
          rw [Nat.zero_add] at h2
          rw [h1] at h2
          dsimp only at h2
          omega
        obtain ⟨b, preB, hneB⟩ := avoids2 (n - m) (by omega) (by omega)
        have preAll : Prefix image g (stop l) a b n := by
          have := preG.trans preB
          rwa [show m + (n - m) = n by omega] at this
        have hbz := prefix_unique preAll pre1
        exact hneB (hbz ▸ hit.result.1.pc)
    subst hnm
    have hzz : z = z' := prefix_unique pre1 preG
    have hqr : qs = rs := by
      have e1 := tr1 0
      have e2 := trG 0
      rw [Nat.zero_add, Alias29.U2752.SignerLog.Scan.TargetStages.Issue.calls_zero,
        List.append_nil] at e1 e2
      exact e1.symm.trans e2
    exact ⟨hzz, hqr, hneNone⟩

/-! ### 4. `paid_common` (3B.2), `paid_separate` (3B.3), and `paid_covers` (3B.4) -/

theorem paid_common {D : Finset Query} (p : Place) (l : Layer)
    (t : Tri (layerNumber l).val) (c : Fin (newCT (layerNumber l).succ.val))
    (r s : PaidCell D p l → Option Ans) (b e : Opp (layerNumber l).val)
    (left : paidHit (D := D) p l t c r b) (right : paidHit (D := D) p l t c s e)
    (compat : ∀ j x y, r j = some x → s j = some y → x = y) :
    r = s ∧ b = e := by
  obtain ⟨h₁, a₁, G₁, qs₁, z₁, st₁, run₁, cov₁, rfl, opp₁⟩ := left
  obtain ⟨h₂, a₂, G₂, qs₂, z₂, st₂, run₂, cov₂, rfl, opp₂⟩ := right
  obtain ⟨x₁, d₁, w₁, u₁, o₁, v₁, y₁, bs₁, launch₁, entry₁, rfl, same₁, carry₁, tleaf₁,
    build₁, sh₁, ready₁⟩ := st₁
  obtain ⟨x₂, d₂, w₂, u₂, o₂, v₂, y₂, bs₂, launch₂, entry₂, rfl, same₂, carry₂, tleaf₂,
    build₂, sh₂, ready₂⟩ := st₂
  let g := glue x₁.h x₂.h qs₁
  have hcommon : ∀ q ∈ qs₁, q ∈ qs₂ → x₁.h q = x₂.h q := by
    intro q hq1 hq2
    obtain ⟨j, rfl⟩ := cov₁ q hq1
    exact compat j (x₁.h j.val.val) (x₂.h j.val.val)
      (by simp [seenMap, hq1]) (by simp [seenMap, hq2])
  have hag1 : ∀ q ∈ qs₁, g q = x₁.h q := glue_left qs₁
  have hag2 : ∀ q ∈ qs₂, g q = x₂.h q := glue_right hcommon
  obtain ⟨cs₁, _⟩ := ready₁.caller sh₁ entry₁.req.pad
  obtain ⟨cs₂, _⟩ := ready₂.caller sh₂ entry₂.req.pad
  have hside : Alias29.U2752.LogHeap.Logical.Traverse.Side l a₁ a₂ :=
    (callSide_of_same entry₁ entry₂ same₁ same₂ carry₁ carry₂).atSeek ready₁ ready₂
  have htree : (taggedInputs (layerNumber l) p t).tree.toNat = treeNumber x₁.p l :=
    (taggedInputs_tree p l t).trans (treeNumber_eq_of_same same₁).symm
  have hperm : Alias29.U2752.LogHeap.Logical.Traverse.PaidOffersAt x₁.p l a₁ :=
    fun z' fr => entry_callbackPaid entry₁ (ready₁.frame.trans fr)
  obtain ⟨tag, qsG, zG₁, _, runG₁, _, peer⟩ :=
    togetherPaid g htree ready₁.seek cs₁ hperm (shape_zero l) rfl (links_zero l) .empty zeroArchive
  obtain ⟨zG₂, runG₂⟩ := peer a₂ ready₂.seek cs₂ hside
  have st₁' : startsPaid p l t c x₁.h a₁ :=
    ⟨x₁, d₁, w₁, u₁, o₁, v₁, y₁, bs₁, launch₁, entry₁, rfl, same₁, carry₁, tleaf₁,
      build₁, sh₁, ready₁⟩
  have st₂' : startsPaid p l t c x₂.h a₂ :=
    ⟨x₂, d₂, w₂, u₂, o₂, v₂, y₂, bs₂, launch₂, entry₂, rfl, same₂, carry₂, tleaf₂,
      build₂, sh₂, ready₂⟩
  obtain ⟨hz1, hq1, hne1⟩ := replayed_hit p l t c st₁' run₁ runG₁ hag1
  obtain ⟨hz2, hq2, _⟩ := replayed_hit p l t c st₂' run₂ runG₂ hag2
  cases htag : tag with
  | none => exact absurd htag hne1
  | some GG =>
    subst htag
    have hqeq : qs₁ = qs₂ := hq1.trans hq2.symm
    refine ⟨?_, ?_⟩
    · funext j
      unfold seenMap
      rw [hqeq]
      split_ifs with hj
      · exact congrArg some (hcommon _ (hqeq ▸ hj) hj)
      · rfl
    · subst hz1; subst hz2
      exact showsOpp_unique runG₁.result.1 runG₂.result.1 opp₁ opp₂

/-! Selected-side analogue of showsOpp_unique. See ReaderLinkTerminalUnique2752. -/
private theorem picked_chosen_eq {l : Layer} {p : Place} {z : MachineState}
    {a b : Lower.Pairs} (pa : Picked p l a z) (pb : Picked p l b z) :
    Lower.chosen (lower l) (row p l) 0 a = Lower.chosen (lower l) (row p l) 0 b := by
  have top : a (depth p l) = b (depth p l) :=
    Prod.ext (pa.left.symm.trans pb.left) (pa.right.symm.trans pb.right)
  have zero := trail_pairs_eq pa.trail pb.trail top (Lower.depth (lower l) (row p l)) le_rfl
  rw [Nat.sub_self] at zero
  unfold Lower.chosen
  rw [zero]

open Alias29.U2752.LogHeap.Logical
  (pairsOf trail_pairs trail_move chosen_slot view_words words_eq) in
private theorem won_chosen_eq {l : Layer} {I : Inputs} {G : Heap} {v x : MachineState}
    {p : Place} {a b : Lower.Pairs} (first : Won l I G v) (second : Won l I G x)
    (pa : Picked p l a v) (pb : Picked p l b x) :
    let u := Lower.chosen (lower l) (row p l) 0 a
    let w := Lower.chosen (lower l) (row p l) 0 b
    v.getMem u = x.getMem w ∧ v.getMem (u + 8) = x.getMem (w + 8) := by
  obtain ⟨t,r₁,vt⟩ := first.view
  obtain ⟨s,r₂,xs⟩ := second.view
  obtain ⟨d,pv,px,_⟩ := first.shared second p
  have tr := trail_pairs p r₁ first.links
  have moved : Picked p l (pairsOf l p t) v := by
    have lv : ∀ j, j < depth p l →
        v.getMem (Lower.chosen (lower l) (row p l) (j+1) (pairsOf l p t) + 16) =
        t.getMem (Lower.chosen (lower l) (row p l) (j+1) (pairsOf l p t) + 16) := by
      intro j hj
      obtain ⟨i,slot⟩ := chosen_slot r₁ first.links p (j := j+1) hj
      exact (view_words r₁.real vt slot).2.2
    have tv := trail_move tr vt.1 vt.2.1 lv
    exact ⟨tv.left,tv.right,tv.trail,first.digits⟩
  obtain ⟨i,slot⟩ := chosen_slot r₁ first.links p (j := 0) (Nat.zero_le _)
  have left := view_words r₁.real vt slot
  have right := view_words r₂.real xs slot
  have both := words_eq r₁.real r₂.real slot
  dsimp only
  rw [picked_chosen_eq pa moved, picked_chosen_eq pb px, picked_chosen_eq pv moved]
  exact ⟨left.1.trans (both.1.trans right.1.symm),
    left.2.1.trans (both.2.1.trans right.2.1.symm)⟩

theorem terminal_compatible {D : Finset Query} {p : Place} {l : Layer}
    {t : Tri (layerNumber l).val} {c : Fin (newCT (layerNumber l).succ.val)}
    {r s : PaidCell D p l → Option Ans} {b e : Opp (layerNumber l).val}
    {idx : Fin (leaves (layerNumber l).val)} {n m : BitVec 129}
    (left : PaidTerminalNode p l t c r b idx n) (right : PaidTerminalNode p l t c s e idx m)
    (compat : ∀ j x y, r j = some x → s j = some y → x = y) : n = m := by
  obtain ⟨h₁, a₁, G₁, qs₁, z₁, st₁, run₁, cov₁, rfl, opp₁, pairs₁, pick₁, value₁⟩ := left
  obtain ⟨h₂, a₂, G₂, qs₂, z₂, st₂, run₂, cov₂, rfl, opp₂, pairs₂, pick₂, value₂⟩ := right
  obtain ⟨x₁, d₁, w₁, u₁, o₁, v₁, y₁, bs₁, launch₁, entry₁, rfl, same₁, carry₁, tleaf₁,
    build₁, sh₁, ready₁⟩ := st₁
  obtain ⟨x₂, d₂, w₂, u₂, o₂, v₂, y₂, bs₂, launch₂, entry₂, rfl, same₂, carry₂, tleaf₂,
    build₂, sh₂, ready₂⟩ := st₂
  let g := glue x₁.h x₂.h qs₁
  have hcommon : ∀ q ∈ qs₁, q ∈ qs₂ → x₁.h q = x₂.h q := by
    intro q hq1 hq2
    obtain ⟨j, rfl⟩ := cov₁ q hq1
    exact compat j (x₁.h j.val.val) (x₂.h j.val.val)
      (by simp [seenMap, hq1]) (by simp [seenMap, hq2])
  have hag1 : ∀ q ∈ qs₁, g q = x₁.h q := glue_left qs₁
  have hag2 : ∀ q ∈ qs₂, g q = x₂.h q := glue_right hcommon
  obtain ⟨cs₁, _⟩ := ready₁.caller sh₁ entry₁.req.pad
  obtain ⟨cs₂, _⟩ := ready₂.caller sh₂ entry₂.req.pad
  have hside : Alias29.U2752.LogHeap.Logical.Traverse.Side l a₁ a₂ :=
    (callSide_of_same entry₁ entry₂ same₁ same₂ carry₁ carry₂).atSeek ready₁ ready₂
  have htree : (taggedInputs (layerNumber l) p t).tree.toNat = treeNumber x₁.p l :=
    (taggedInputs_tree p l t).trans (treeNumber_eq_of_same same₁).symm
  have hperm : Alias29.U2752.LogHeap.Logical.Traverse.PaidOffersAt x₁.p l a₁ :=
    fun z' fr => entry_callbackPaid entry₁ (ready₁.frame.trans fr)
  obtain ⟨tag, qsG, zG₁, _, runG₁, _, peer⟩ :=
    togetherPaid g htree ready₁.seek cs₁ hperm (shape_zero l) rfl (links_zero l) .empty zeroArchive
  obtain ⟨zG₂, runG₂⟩ := peer a₂ ready₂.seek cs₂ hside
  have st₁' : startsPaid p l t c x₁.h a₁ :=
    ⟨x₁, d₁, w₁, u₁, o₁, v₁, y₁, bs₁, launch₁, entry₁, rfl, same₁, carry₁, tleaf₁,
      build₁, sh₁, ready₁⟩
  have st₂' : startsPaid p l t c x₂.h a₂ :=
    ⟨x₂, d₂, w₂, u₂, o₂, v₂, y₂, bs₂, launch₂, entry₂, rfl, same₂, carry₂, tleaf₂,
      build₂, sh₂, ready₂⟩
  obtain ⟨hz1, hq1, hne1⟩ := replayed_hit p l t c st₁' run₁ runG₁ hag1
  obtain ⟨hz2, hq2, _⟩ := replayed_hit p l t c st₂' run₂ runG₂ hag2
  cases htag : tag with
  | none => exact absurd htag hne1
  | some GG =>
    subst htag
    subst hz1
    subst hz2
    obtain ⟨lo,hi⟩ := won_chosen_eq runG₁.result.1 runG₂.result.1 pick₁ pick₂
    rw [row_placeAt] at lo hi
    dsimp only at value₁ value₂
    rw [value₁,value₂,lo,hi]

#print axioms picked_chosen_eq
#print axioms won_chosen_eq
#print axioms terminal_compatible

theorem paidHit.reply_paidRow {D : Finset Query} {p : Place} {l : Layer}
    {t : Tri (layerNumber l).val} {c : Fin (newCT (layerNumber l).succ.val)}
    {r : PaidCell D p l → Option Ans} {b : Opp (layerNumber l).val}
    (record : paidHit p l t c r b) {j : PaidCell D p l} {v : Ans}
    (reply : r j = some v) : ∃ q : Place, PaidRow q l j.val.val := by
  obtain ⟨h,a,G,qs,z,start,run,_,rfl,_⟩ := record
  have mem : j.val.val ∈ qs := by
    by_contra absent
    simp [seenMap,absent] at reply
  obtain ⟨x,d,w,u,o,v₀,y,bs,launch,entry,rfl,same,carry,tag,build,shared,ready⟩ := start
  have start' : startsPaid p l t c x.h a :=
    ⟨x,d,w,u,o,v₀,y,bs,launch,entry,rfl,same,carry,tag,build,shared,ready⟩
  obtain ⟨caller,_⟩ := ready.caller shared entry.req.pad
  have tree : (taggedInputs (layerNumber l) p t).tree.toNat = treeNumber x.p l :=
    (taggedInputs_tree p l t).trans (treeNumber_eq_of_same same).symm
  have permit : Alias29.U2752.LogHeap.Logical.Traverse.PaidOffersAt x.p l a :=
    fun _ fr => entry_callbackPaid entry (ready.frame.trans fr)
  obtain ⟨_,rs,_,_,next,reads,_⟩ :=
    togetherPaid x.h tree ready.seek caller permit (shape_zero l) rfl (links_zero l) .empty zeroArchive
  obtain ⟨_,trace,_⟩ := replayed_hit p l t c start' run next (fun _ _ => rfl)
  exact ⟨x.p,reads j.val.val (trace ▸ mem)⟩

theorem paid_separate {D : Finset Query} (p : Place) (l : Layer)
    (t : Tri (layerNumber l).val) (c : Fin (newCT (layerNumber l).succ.val))
    (v : PaidCell D p l → Ans) (r : PaidCell D p l → Option Ans)
    (b : Opp (layerNumber l).val)
    (hit : paidHit (D := D) p l t c r b) (matchR : Cylinders.matchesBlock r v) :
    ¬ paidVisit (D := D) p l t c v := by
  intro visit
  obtain ⟨h₁, a₁, G₁, qs₁, z₁, st₁, run₁, cov₁, rfl, _⟩ := hit
  obtain ⟨x₁, d₁, w₁, u₁, o₁, v₁, y₁, bs₁, launch₁, entry₁, rfl, same₁, carry₁, tleaf₁,
    build₁, sh₁, ready₁⟩ := st₁
  obtain ⟨x₂, d₂, w₂, u₂, o₂, target₂, launch₂, entry₂, all₂, same₂, carry₂, tleaf₂, bad₂⟩ := visit
  obtain ⟨v₂, bs₂, build₂, stored₂⟩ := entry₂.tagged_builder tleaf₂
  have sh₂ : Shared l (taggedInputs (layerNumber l) p t) v₂ := by
    have hsrc := tagged_source same₂ entry₂.req
      (by obtain ⟨_, lead₂, _⟩ := build₂.cut; exact lead₂)
      (by obtain ⟨_, _, built₂⟩ := build₂.cut; exact built₂)
      stored₂
    exact ⟨hsrc.1, hsrc.2, fun _ hf _ hk => taggedInputs_bit hf hk⟩
  obtain ⟨a₂, jSetup, preSetup, _, capSetup, ready₂⟩ := build₂.setupSeek sh₂ entry₂.counts
  obtain ⟨cs₁, _⟩ := ready₁.caller sh₁ entry₁.req.pad
  obtain ⟨cs₂, searchRoom⟩ := ready₂.caller sh₂ entry₂.req.pad
  have hside : Alias29.U2752.LogHeap.Logical.Traverse.Side l a₁ a₂ :=
    (callSide_of_same entry₁ entry₂ same₁ same₂ carry₁ carry₂).atSeek ready₁ ready₂
  have htree : (taggedInputs (layerNumber l) p t).tree.toNat = treeNumber x₁.p l :=
    (taggedInputs_tree p l t).trans (treeNumber_eq_of_same same₁).symm
  have hperm : Alias29.U2752.LogHeap.Logical.Traverse.PaidOffersAt x₁.p l a₁ :=
    fun z' fr => entry_callbackPaid entry₁ (ready₁.frame.trans fr)
  obtain ⟨tag, qsG, zG₁, _, runG₁, _, peer⟩ :=
    togetherPaid x₂.h htree ready₁.seek cs₁ hperm (shape_zero l) rfl (links_zero l) .empty zeroArchive
  obtain ⟨zG₂, runG₂⟩ := peer a₂ ready₂.seek cs₂ hside
  have hag : ∀ q ∈ qs₁, x₂.h q = x₁.h q := by
    intro q hq
    obtain ⟨j, rfl⟩ := cov₁ q hq
    have hm := matchR j (x₁.h j.val.val) (by simp [seenMap, hq])
    exact (all₂ j).symm.trans hm
  have st₁' : startsPaid p l t c x₁.h a₁ :=
    ⟨x₁, d₁, w₁, u₁, o₁, v₁, y₁, bs₁, launch₁, entry₁, rfl, same₁, carry₁, tleaf₁,
      build₁, sh₁, ready₁⟩
  obtain ⟨_, _, hne⟩ := replayed_hit p l t c st₁' run₁ runG₁ hag
  cases htag : tag with
  | none => exact absurd htag hne
  | some GG =>
    subst htag
    obtain ⟨pairs₂, args₂, _⟩ := build_inputs_of_won entry₂ ready₂ runG₂
    obtain ⟨zEnd, jCut, treeCut, capCut, _⟩ :=
      _root_.Alias29.U2752.SignerLog.Scan.PathWindow.cut x₂.h args₂ runG₂.result.1.pc runG₂.result.1.one
    obtain ⟨kPre, preEntry, roomEntry⟩ := entry₂.pre
    obtain ⟨kBuild, preBuild, _, capBuild⟩ := build₂.path
    obtain ⟨kRun, preRun, _, capRun⟩ := runG₂.path
    have full : TreePath x₂.h l u₂ zEnd (kPre + (4 + kBuild) + jSetup + kRun + jCut) :=
      ⟨(((preEntry.trans preBuild).trans preSetup).trans preRun).trans treeCut.path, treeCut.pc⟩
    have hroom : kPre + (4 + kBuild) + jSetup + kRun + jCut ≤ CYCLE_LIMIT := by
      have hreq := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.request_room x₂.p l
      have hall : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.allowance l ≤ CYCLE_LIMIT := by
        cases l <;> decide
      unfold depth at hreq
      omega
    have heq := (full.result hroom).1
    exact bad₂ ((congrArg MachineState.pc heq).trans treeCut.pc)

open Alias29.U2752.KeygenPath (queryTrace selfRunUntil)

theorem builder_unclassified {x : Paid} {d w u o v : MachineState} {l : Layer} {y : ℕ}
    {bs : List Query} (entry : Entry x d w l y u o) (build : Builder x.h l o v bs)
    {q : Query} (mem : q ∈ bs) : row2752 q = none := by
  obtain ⟨t,r,rs,i,b,lead,_,inner⟩ :=
    _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.buildOne x.h entry.req.pc entry.req.base entry.req.link
  obtain ⟨_,_,tr₁,_⟩ := build.path
  obtain ⟨_,_,tr₂,_⟩ := b.path
  have eq := Alias29.U2752.LowerLeaf.traceLength tr₁ tr₂ (build.length.trans b.length.symm)
  rw [eq] at mem
  have pc : r.pc = Alias29.U2752.LowerLeaf.base l := lead.pc.trans (by cases l <;> rfl)
  have sp : r.getReg .x2 = 0x18d0 := (lead.kept _ (by decide)).trans entry.req.base
  have any (a : Uniform2752.Reuse.Mask.Addr) :=
    (Alias29.U2752.LowerLeaf.installedQueries a pc pc sp sp rfl rfl inner inner b.length b.length).2 q mem
  cases h : row2752 q with
  | none => rfl
  | some row =>
    have bad := ((any (.top 0)).2 row h).symm.trans ((any (.top 1)).2 row h)
    exact absurd bad (by decide)

def callerReads (h : Hash) (l : Layer) (o : MachineState) :=
  queryTrace h (selfRunUntil image (stop l) CYCLE_LIMIT o)

theorem result_bound {h : Hash} {l : Layer} {o z v : MachineState}
    {n m r k : ℕ} {pairs : Lower.Pairs}
    (a : Prefix image h (stop l) o z n) (b : Prefix image h (stop l) o v m)
    (args : Attached.Inputs l r k pairs z) (pc : z.pc = resultPC l) (one : z.getReg .x10 = 1)
    (other : v.pc = resultPC l) : m ≤ n := by
  obtain ⟨e,j,path,_,_,avoids⟩ := cut_avoids_result h args pc one
  have endAt : Endpoint image (stop l) e := Or.inl (Or.inl path.pc)
  have le : m ≤ n + j := by
    by_contra gt
    have full := (a.trans path.path).finish endAt (Nat.le_of_not_ge gt)
    have rem := congrArg Prod.snd (b 0)
    rw [Nat.zero_add,full] at rem
    dsimp only at rem
    omega
  by_contra lt
  obtain ⟨v',pre,ne⟩ := avoids (m-n) (by omega) (by omega)
  have both := a.trans pre
  rw [show n + (m-n) = m by omega] at both
  exact ne ((congrArg MachineState.pc (prefix_unique both b)).trans other)

def reportNode (l : Layer) (r : ℕ) (pairs : Lower.Pairs) (z : MachineState) :=
  let ptr := Lower.chosen (lower l) r 0 pairs
  BitVec.ofNat 129 (HT3.value (z.getMem ptr) (z.getMem (ptr + 8)))

theorem paid_record_with_result {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    {x : Paid} {d w u o : MachineState} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u o)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o t)
    (hit : (treeRun x.h u l).1.pc = successPC l) :
    ∃ qs b, heapPaid x.p l qs ∧ paidHit (D := D) p l t c (seenMap D p l x.h qs) b ∧
      (∃ a z n m, Prefix image x.h (stop l) u a n ∧ TracePrefix x.h (stop l) a z m qs ∧
        n + m ≤ _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.allowance l) ∧
      (∀ q ∈ callerReads x.h l o, row2752 q ≠ none →
        ∃ j : PaidCell D p l, j.val.val = q ∧ seenMap D p l x.h qs j = some (x.h q)) ∧
      (∀ z n, Prefix image x.h (stop l) o z n →
        Attached.Route.Report _root_.Alias29.U2752.SignerLog.Scan.retryExtra x.p l o z → z.getReg .x10 = 1 →
        ∀ pairs, Picked x.p l pairs z →
        ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
          PaidTerminalNode p l t c (seenMap D p l x.h qs) b i (reportNode l i.val pairs z)) ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        readTarget (treeRun x.h u l).1 = (b i).val % newCT (layerNumber l).val := by
  obtain ⟨v₀, bs, build, stored⟩ := entry.tagged_builder tag
  have sh : Shared l (taggedInputs (layerNumber l) p t) v₀ := by
    have hsrc := tagged_source same entry.req
      (by obtain ⟨_, lead₀, _⟩ := build.cut; exact lead₀)
      (by obtain ⟨_, _, built₀⟩ := build.cut; exact built₀)
      stored
    exact ⟨hsrc.1, hsrc.2, fun _ hf _ hk => taggedInputs_bit hf hk⟩
  obtain ⟨a, jSetup, preSetup, trSetup, capSetup, ready⟩ := build.setupSeek sh entry.counts
  obtain ⟨cs, searchRoom⟩ := ready.caller sh entry.req.pad
  have htree : (taggedInputs (layerNumber l) p t).tree.toNat = treeNumber x.p l :=
    (taggedInputs_tree p l t).trans (treeNumber_eq_of_same same).symm
  have hperm : Alias29.U2752.LogHeap.Logical.Traverse.PaidOffersAt x.p l a :=
    fun z' fr => entry_callbackPaid entry (ready.frame.trans fr)
  obtain ⟨tagRes, qs, z, _, run, paidQs, _⟩ :=
    togetherPaid x.h htree ready.seek cs hperm (shape_zero l) rfl (links_zero l) .empty zeroArchive
  obtain ⟨kPre, preEntry, roomEntry⟩ := entry.pre
  obtain ⟨kBuild, preBuild, trBuild, capBuild⟩ := build.path
  obtain ⟨kRun, preRun, trRun, capRun⟩ := run.path
  cases htag : tagRes with
  | none =>
    subst htag
    obtain ⟨pc0, zero0, _⟩ := run.result
    obtain ⟨zMiss, preMiss, miss⟩ := extend_zero preRun pc0 zero0
    have fullMiss := ((preEntry.trans preBuild).trans preSetup).trans preMiss
    have endMiss : Endpoint image (stop l) zMiss := Or.inl (Or.inr (Or.inl miss))
    have hroom : kPre + (4 + kBuild) + jSetup + (kRun + 4) ≤ CYCLE_LIMIT := by
      have hreq := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.request_room x.p l
      have hall : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.allowance l ≤ CYCLE_LIMIT := by
        cases l <;> decide
      unfold depth at hreq
      omega
    have heq := fullMiss.finish endMiss hroom
    have hpc : (treeRun x.h u l).1.pc = missPC l := by
      change (Alias29.U2752.SignerLog.Scan.TargetStages.Issue.observe image x.h (stop l)
        CYCLE_LIMIT u).1.pc = missPC l
      rw [heq]
      exact miss
    rw [hit] at hpc
    cases l <;> exact absurd hpc (by decide)
  | some G =>
    subst htag
    obtain ⟨b, hshows⟩ := exists_showsOpp run.result.1
    have hcov : ∀ q ∈ qs, ∃ j : PaidCell D p l, j.val.val = q :=
      fun q hq => paidCell_of_paidRow hb same (paidQs q hq)
    have hst : startsPaid p l t c x.h a :=
      ⟨x, d, w, u, o, v₀, y, bs, launch, entry, rfl, same, carry, tag, build, sh, ready⟩
    obtain ⟨pairs, args, pick⟩ := build_inputs_of_won entry ready run
    refine ⟨qs, b, paidQs, ⟨x.h, a, G, qs, z, hst, run, hcov, rfl, hshows⟩, ?_, ?_, ?_, ?_⟩
    · refine ⟨a,z,_,_,(preEntry.trans preBuild).trans preSetup,trRun,?_⟩
      have hreq := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.request_room x.p l
      omega
    · intro q mem hasRow
      have room : 4 + kBuild + jSetup + kRun ≤ CYCLE_LIMIT := by
        have hall : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.allowance l ≤ CYCLE_LIMIT := by
          cases l <;> decide
        have hreq := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.request_room x.p l
        omega
      have tr := (trBuild.trans trSetup).trans trRun
      rw [List.append_nil] at tr
      have calls := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue.through_result tr args
        run.result.1.pc run.result.1.one room
      rw [callerReads,calls,List.mem_append] at mem
      have seen := mem.resolve_left (fun h => hasRow (builder_unclassified entry build h))
      obtain ⟨j,eq⟩ := hcov q seen
      exact ⟨j,eq,by simp only [seenMap,eq,if_pos seen]⟩
    · intro v n pre rep one ps picked i hi
      have path := (preBuild.trans preSetup).trans preRun
      have saved := entry.req.toSaved.move rep.frame rep.base
      have args' := picked.inputs saved ((rep.selected one).1.trans entry.req.cursor)
      have len := Nat.le_antisymm
        (result_bound path pre args run.result.1.pc run.result.1.one rep.back)
        (result_bound pre path args' rep.back one run.result.1.pc)
      subst n
      have sameState := prefix_unique pre path
      subst v
      have hr := (row_placeAt l i).trans hi.symm
      have hd := depth_eq_of_row hr
      have lift : Picked (placeAt l i) l ps z := by
        refine ⟨?_,?_,?_,picked.digits⟩
        · rw [hd]; exact picked.left
        · rw [hd]; exact picked.right
        · rw [hr]; exact picked.trail
      exact ⟨x.h,a,G,qs,z,hst,run,hcov,rfl,hshows,ps,lift,rfl⟩
    intro i hi
    obtain ⟨zEnd, jCut, treeCut, capCut, out⟩ :=
      _root_.Alias29.U2752.SignerLog.Scan.PathWindow.cut x.h args run.result.1.pc run.result.1.one
    have full : TreePath x.h l u zEnd (kPre + (4 + kBuild) + jSetup + kRun + jCut) :=
      ⟨(((preEntry.trans preBuild).trans preSetup).trans preRun).trans treeCut.path, treeCut.pc⟩
    have hroom : kPre + (4 + kBuild) + jSetup + kRun + jCut ≤ CYCLE_LIMIT := by
      have hreq := _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.request_room x.p l
      have hall : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.allowance l ≤ CYCLE_LIMIT := by
        cases l <;> decide
      unfold depth at hreq
      omega
    have heq := (full.result hroom).1
    rw [heq, _root_.Alias29.U2752.SignerLog.Scan.TargetStages.path_target out, hi,
      ← hshows x.p i hi pairs pick]
    have hdiv : Lower.divisor (lower l) = newCT (layerNumber l).val := by cases l <;> rfl
    rw [hdiv]

theorem paid_record_with_trace {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    {x : Paid} {d w u o : MachineState} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u o)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o t)
    (hit : (treeRun x.h u l).1.pc = successPC l) :
    ∃ qs b, heapPaid x.p l qs ∧ paidHit (D := D) p l t c (seenMap D p l x.h qs) b ∧
      (∃ a z n m, Prefix image x.h (stop l) u a n ∧ TracePrefix x.h (stop l) a z m qs ∧
        n + m ≤ _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.allowance l) ∧
      (∀ q ∈ callerReads x.h l o, row2752 q ≠ none →
        ∃ j : PaidCell D p l, j.val.val = q ∧ seenMap D p l x.h qs j = some (x.h q)) ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        readTarget (treeRun x.h u l).1 = (b i).val % newCT (layerNumber l).val := by
  obtain ⟨qs,b,paid,ok,trace,reads,_,target⟩ :=
    paid_record_with_result hb p l t c launch entry same carry tag hit
  exact ⟨qs,b,paid,ok,trace,reads,target⟩

theorem paid_record_with_rows {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    {x : Paid} {d w u o : MachineState} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u o)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o t)
    (hit : (treeRun x.h u l).1.pc = successPC l) :
    ∃ qs b, heapPaid x.p l qs ∧ paidHit (D := D) p l t c (seenMap D p l x.h qs) b ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        readTarget (treeRun x.h u l).1 = (b i).val % newCT (layerNumber l).val := by
  obtain ⟨qs,b,paid,ok,_,_,target⟩ :=
    paid_record_with_trace hb p l t c launch entry same carry tag hit
  exact ⟨qs,b,paid,ok,target⟩

theorem paidHit.entry_success_of_match {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    {p : Place} {l : Layer} {t : Tri (layerNumber l).val}
    {c : Fin (newCT (layerNumber l).succ.val)}
    {r : PaidCell D p l → Option Ans} {b : Opp (layerNumber l).val}
    (record : paidHit p l t c r b)
    {x : Paid} {d w u o : MachineState} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u o)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o t)
    (matches : Cylinders.matchesBlock r (fun j => x.h j.val.val)) :
    (treeRun x.h u l).1.pc = successPC l ∧
    ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
      readTarget (treeRun x.h u l).1 = (b i).val % newCT (layerNumber l).val := by
  let block : PaidCell D p l → Ans := fun j => x.h j.val.val
  have win : (treeRun x.h u l).1.pc = successPC l := by
    by_contra miss
    exact paid_separate p l t c block r b record matches
      ⟨x,d,w,u,o,y,launch,entry,(fun _ => rfl),same,carry,tag,miss⟩
  obtain ⟨qs,b',_,physical,next⟩ := paid_record_with_rows hb p l t c launch entry same carry tag win
  have physicalMatch : Cylinders.matchesBlock (seenMap D p l x.h qs) block :=
    (matches_seenMap x.h qs block).2 (fun _ _ => rfl)
  have words : b = b' := (paid_common p l t c r _ b b' record physical
    (fun j a b ha hb => (matches j a ha).symm.trans (physicalMatch j b hb))).2
  exact ⟨win,by simpa only [words] using next⟩

theorem paidHit.caller_support {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    {p : Place} {l : Layer} {t : Tri (layerNumber l).val}
    {c : Fin (newCT (layerNumber l).succ.val)}
    {r : PaidCell D p l → Option Ans} {b : Opp (layerNumber l).val}
    (record : paidHit p l t c r b)
    {x : Paid} {d w u o : MachineState} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u o)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o t)
    (matched : Cylinders.matchesBlock r (fun j => x.h j.val.val))
    {q : Query} (mem : q ∈ callerReads x.h l o) (rowQ : row2752 q ≠ none) :
    ∃ j : PaidCell D p l, j.val.val = q ∧ r j = some (x.h q) := by
  have win := (record.entry_success_of_match hb launch entry same carry tag matched).1
  obtain ⟨qs,b',_,hit,_,support,_⟩ :=
    paid_record_with_trace hb p l t c launch entry same carry tag win
  have match' : Cylinders.matchesBlock (seenMap D p l x.h qs) (fun j => x.h j.val.val) :=
    (matches_seenMap _ _ _).mpr (fun _ _ => rfl)
  have eq := (paid_common p l t c r _ b b' record hit
    (fun j a a' ha ha' => (matched j a ha).symm.trans (match' j a' ha'))).1
  rw [eq]
  exact support q mem rowQ

theorem paid_record {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    {x : Paid} {d w u o : MachineState} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u o)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o t)
    (hit : (treeRun x.h u l).1.pc = successPC l) :
    ∃ qs b, paidHit (D := D) p l t c (seenMap D p l x.h qs) b ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        readTarget (treeRun x.h u l).1 = (b i).val % newCT (layerNumber l).val := by
  obtain ⟨qs,b,_,record,target⟩ := paid_record_with_rows hb p l t c launch entry same carry tag hit
  exact ⟨qs,b,record,target⟩

theorem paid_covers {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    {x : Paid} {d w u o : MachineState} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u o)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o t)
    (hit : (treeRun x.h u l).1.pc = successPC l)
    (v : PaidCell D p l → Ans) (all : fullBlock v x.h) :
    ∃ r b, paidHit (D := D) p l t c r b ∧ Cylinders.matchesBlock r v ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        readTarget (treeRun x.h u l).1 = (b i).val % newCT (layerNumber l).val := by
  obtain ⟨qs,b,record,target⟩ := paid_record hb p l t c launch entry same carry tag hit
  exact ⟨seenMap D p l x.h qs,b,record,(matches_seenMap x.h qs v).mpr (fun j _ => all j),target⟩

/-! ### 5. Unified `Calls D` (`paidFocusedCalls`) and unconditional `Reader.{ft, fs, fb, fo}` -/

def paidCylinders {D : Finset Query} (p : Place) (l : Layer)
    (t : Tri (layerNumber l).val) (c : Fin (newCT (layerNumber l).succ.val)) :
    Cylinders (PaidCell D p l) (layerNumber l).val where
  success := paidHit (D := D) p l t c
  common := paid_common p l t c

def paidLayer {D : Finset Query} (p : Place) (l : Layer) :
    Paid (PaidCell D p l) (layerNumber l).val where
  successes t c := paidCylinders p l t c
  zero := paidVisit (D := D) p l
  separate t c v r o hit m := paid_separate p l t c v r o hit m

/-- One single shared `Calls D` installing paid upper cylinders (`ht2`, `ht1`, `ht0`)
and focused post-seek isolated owner exits (`ownerExitOne`). -/
def paidFocusedCalls {D : Finset Query} (base : Calls D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) : Calls D where
  ht3 := base.ht3
  ht2 d := paidLayer (0, 0, 0, d) .ht2
  ht1 s := paidLayer (0, 0, s) .ht1
  ht0 b := paidLayer (0, b) .ht0
  ownerExitOne := (focusedCalls base E (focusedEntry input)).ownerExitOne

theorem paidFocusedCalls_visits {D : Finset Query} (base : Calls D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    PaidVisits (paidFocusedCalls base input) where
  top _ _ _ _ z := z
  suffix _ _ _ _ z := z
  branch _ _ _ _ z := z

/-- Unconditional `Reader.ft` on the shared `paidFocusedCalls`. -/
def reader_ft {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (base : Calls D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (t : Fin 412) (x : D → Ans) :
    UpperFacts (Ut₀ hb (paidFocusedCalls base input)) t x 3 :=
  recordedTop _ hb (paidFocusedCalls_visits base input).records t x

/-- Unconditional `Reader.fs` on the shared `paidFocusedCalls`. -/
def reader_fs {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (base : Calls D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (s : Tail) (x : D → Ans) :
    UpperFacts (Us₀ hb (paidFocusedCalls base input)) s x 2 :=
  recordedSuffix _ hb (paidFocusedCalls_visits base input).records s x

/-- Unconditional `Reader.fb` on the shared `paidFocusedCalls`. -/
def reader_fb {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (base : Calls D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (b : Branch) (x : D → Ans) :
    UpperFacts (Ub₀ hb (paidFocusedCalls base input)) b x 1 :=
  recordedBranch _ hb (paidFocusedCalls_visits base input).records b x

/-- Unconditional `Reader.fo` on the exact same shared `paidFocusedCalls`. -/
def reader_fo {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (base : Calls D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (x : D → Ans) :
    OwnerFacts (Uo₀ hb (paidFocusedCalls base input)) p x := by
  have heq : paidFocusedCalls base input =
      focusedCalls (paidFocusedCalls base input) E (focusedEntry input) := rfl
  rw [heq]
  exact focusedOwnerFacts hb (paidFocusedCalls base input) input p x

#print axioms replayed_hit
#print axioms paidHit_terminalNode
#print axioms paid_common
#print axioms paidHit.reply_paidRow
#print axioms paid_separate
#print axioms paidHit.entry_success_of_match
#print axioms builder_unclassified
#print axioms paidHit.caller_support
#print axioms result_bound
#print axioms paid_record_with_result
#print axioms paid_record_with_trace
#print axioms paid_record_with_rows
#print axioms paid_record
#print axioms paid_covers
#print axioms paidFocusedCalls_visits
#print axioms reader_ft
#print axioms reader_fs
#print axioms reader_fb
#print axioms reader_fo
end Uniform2752.Reader.PaidCylinder
end
