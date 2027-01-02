import Uniform2752NoncePaidBase
import Uniform2752NonceGrantMessages
import SignLogUpperQueries2752
import HypertreeLeafAnswer

/-! See ReaderLinkedLeafRecordSource2752.md. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2754.Images (Bank)
open _root_.Uniform2752.CountScreen (newCT)
open Short2755.Primary.RootGame.FitsCert (Tail)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

namespace Cylinders
variable {J : Type} {l : ℕ} (C : Cylinders J l) (v : J → Ans)

def matchedRecord : Option ((J → Option Ans) × Opp l) :=
  if h : ∃ e : (J → Option Ans) × Opp l, C.success e.1 e.2 ∧ matchesBlock e.1 v
  then some (Classical.choose h) else none

theorem matchedRecord_eq_some_iff (e : (J → Option Ans) × Opp l) :
    C.matchedRecord v = some e ↔ C.success e.1 e.2 ∧ matchesBlock e.1 v := by
  unfold matchedRecord
  split_ifs with found
  · let r := Classical.choose found
    have hr : C.success r.1 r.2 ∧ matchesBlock r.1 v := Classical.choose_spec found
    constructor
    · intro eq
      rw [← Option.some.inj eq]
      exact hr
    · rintro ⟨ok, matchE⟩
      obtain ⟨same, out⟩ := C.common r.1 e.1 r.2 e.2 hr.1 ok
        (fun j x y hx hy => (hr.2 j x hx).symm.trans (matchE j y hy))
      exact congrArg some (Prod.ext same out)
  · constructor
    · intro absent
      cases absent
    · intro hit
      exact (found ⟨e,hit⟩).elim

#print axioms matchedRecord_eq_some_iff
end Cylinders

namespace Step
variable {D : Finset Query} {A : Type} {l : ℕ} {R : RowLayout D A} {H : Set D}
    (s : Step R H l) (hb : Bank.book ⊆ D) (C : ∀ a, Paid (R.J a) l)
    (a : A) (y : D → Ans)

def chosenRecord : Option (Tri l × (R.J a → Option Ans) × Opp l) := do
  let z ← s.tag hb a y
  let e ← ((C a).successes z.2.1 z.2.2).matchedRecord (fun j => y (R.block a j))
  pure (z.2.1,e.1,e.2)

theorem chosenRecord_of_success {t : Tri l} {c : Fin (newCT (l + 1))}
    {r : R.J a → Option Ans} {o : Opp l}
    (tagged : s.tag hb a y = some (a,t,c))
    (ok : ((C a).successes t c).success r o) (matchR : Cylinders.matchesBlock r (fun j => y (R.block a j))) :
    s.chosenRecord hb C a y = some (t,r,o) := by
  have eq := (((C a).successes t c).matchedRecord_eq_some_iff (fun j => y (R.block a j)) (r,o)).mpr
    ⟨ok,matchR⟩
  simp only [chosenRecord, tagged, Option.bind_eq_bind, Option.bind_some, eq, Option.pure_def]

#print axioms chosenRecord_of_success
end Step
end
end Uniform2752.Reuse.Mask.LogRows

namespace Uniform2752.Reader.PaidCylinder
open ShrincsGolf
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2752 (legacy2752 LeafAnswer)
open _root_.Alias29.U2754.Images (Bank)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (load layerNumber)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom)
open _root_.Uniform2752.Digest (Place)
open _root_.Uniform2752.Reuse.Mask (RowLayout layoutDeep)
open _root_.Uniform2752.Reuse.Mask.LogRows
  (Tri Opp leaves Calls Cylinders Step top suffix taggedInputs)
open Short2755.Primary.RootGame.FitsCert (Tail)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000
attribute [local irreducible] Bank.book layoutDeep

private def firstAt {D : Finset Query} {A : Type} {R : RowLayout D A} {a : A}
    (k : Fin 3) (p : Place) (record : Option (Tri k.val × (R.J a → Option Ans) × Opp k.val))
    (leaf nonce : ℕ) : Option Query := do
  let (t,r,_) ← record
  if h : leaf < 1024 ∧ nonce < 8 then
    let q := (Atom.first ⟨leaf,h.1⟩ ⟨nonce,h.2⟩).query (load (taggedInputs k p t)) k p
    if ∃ j : R.J a, (R.block a j).val = q ∧ (r j).isSome then some q else none
  else none

def paidNodeAt {D : Finset Query} (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val)) (v : PaidCell D p l → Ans) (leaf : ℕ) : Option (BitVec 129) :=
  if j : leaf < leaves (layerNumber l).val then
    if hit : ∃ e : (PaidCell D p l → Option Ans) × Opp (layerNumber l).val,
      paidHit p l t c e.1 e.2 ∧ Cylinders.matchesBlock e.1 v then
      some (Classical.choose (paidHit_terminalNode (Classical.choose_spec hit).1 ⟨leaf,j⟩))
    else none
  else none

theorem paidNodeAt_of_record {D : Finset Query} {p : Place} {l : Layer}
    {t : Tri (layerNumber l).val} {c : Fin (newCT (layerNumber l).succ.val)}
    {r : PaidCell D p l → Option Ans} {b : Opp (layerNumber l).val}
    {i : Fin (leaves (layerNumber l).val)} {node : BitVec 129} (v : PaidCell D p l → Ans)
    (selected : PaidTerminalNode p l t c r b i node) (matchR : Cylinders.matchesBlock r v) :
    paidNodeAt p l t c v i.val = some node := by
  have found : ∃ e : (PaidCell D p l → Option Ans) × Opp (layerNumber l).val,
      paidHit p l t c e.1 e.2 ∧ Cylinders.matchesBlock e.1 v :=
    ⟨(r,b),selected.hit,matchR⟩
  rw [paidNodeAt, dif_pos i.isLt, dif_pos found]
  apply congrArg some
  have witness := Classical.choose_spec (paidHit_terminalNode (Classical.choose_spec found).1 i)
  exact paidTerminalNode_agree witness selected
    (fun j x y hx hy => ((Classical.choose_spec found).2 j x hx).symm.trans (matchR j y hy))

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch Entry TaggedLeaf)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (rowIndex readTarget successPC)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (treeRun)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (row)
open _root_.Uniform2752.GiveUp.LogRows (addr)
open _root_.Uniform2752.Reuse.Mask.LogRows (fullBlock)

/-- A successful installed paid tip supplies an actual matched-record node. -/
theorem paidNodeAt_of_installed_tip {D : Finset Query} (hb : Bank.book ⊆ D)
    (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    {x : Paid} {d w u o : MachineState} {y : ℕ}
    (launch : Launch x d w) (entry : Entry x d w l y u o)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o t)
    (hit : (treeRun x.h u l).1.pc = successPC l)
    (v : PaidCell D p l → Ans) (all : fullBlock v x.h)
    (i : Fin (leaves (layerNumber l).val)) (rowEq : row x.p l = i.val) :
    ∃ node, paidNodeAt p l t c v i.val = some node := by
  obtain ⟨r,b,_,matchR,tip⟩ :=
    paid_covers_with_tip hb p l t c launch entry same carry tag hit v all
  obtain ⟨z,pairs,k,kEntry,_,_,_,_,_,_,terminal,_⟩ := tip i rowEq
  exact ⟨_, paidNodeAt_of_record v terminal matchR⟩

#print axioms paidNodeAt_of_installed_tip

variable {D : Finset Query} (hb : Bank.book ⊆ D) (input : Input legacy2752.sizes .sign)
    (y : D → Ans)

private abbrev topRecord (t : Fin 412) :=
  (top hb (paidBase hb input)).chosenRecord hb (paidBase hb input).ht2 t y

private abbrev suffixRecord (s : Tail) :=
  (suffix hb (paidBase hb input)).chosenRecord hb (paidBase hb input).ht1 s y

private def suffixAt (tree : ℕ) (ht : tree < 512 * 412) : Tail :=
  (⟨tree % 512,Nat.mod_lt _ (by decide)⟩,⟨tree / 512,by omega⟩)

def paidLeafFirst (layer tree leaf nonce : ℕ) : Option Query :=
  if layer = 2 then
    if ht : tree < 412 then firstAt 2 (0,0,0,⟨tree,ht⟩) (topRecord hb input y ⟨tree,ht⟩) leaf nonce
    else none
  else if layer = 1 then
    if ht : tree < 512 * 412 then
      let s := suffixAt tree ht
      firstAt 1 (0,0,s) (suffixRecord hb input y s) leaf nonce
    else none
  else none

def paidLeafNode (layer tree leaf : ℕ) : Option (BitVec 129) :=
  if layer = 2 then
    if ht : tree < 412 then
      let d : Fin 412 := ⟨tree,ht⟩
      ((top hb (paidBase hb input)).tag hb d y).bind fun data =>
        paidNodeAt (0,0,0,d) .ht2 data.2.1 data.2.2 (fun j => y j.val) leaf
    else none
  else if layer = 1 then
    if ht : tree < 512 * 412 then
      let s := suffixAt tree ht
      ((suffix hb (paidBase hb input)).tag hb s y).bind fun data =>
        paidNodeAt (0,0,s) .ht1 data.2.1 data.2.2 (fun j => y j.val) leaf
    else none
  else none

theorem leaf_node_of_low (l : Fin 4) (w : BitVec 256) (value : Fin (2 ^ 128))
    (low : (LeafAnswer.node l w).toNat % 2 ^ 128 = value.val) :
    BitVec.ofNat 129 value.val = LeafAnswer.node l w := by
  apply BitVec.eq_of_toNat_eq
  have fits : (LeafAnswer.node l w).toNat < 2 ^ 128 := by
    rw [LeafAnswer.node_nat]
    exact (LeafAnswer.bound l w).1.trans (LeafAnswer.bound l w).2
  rw [Nat.mod_eq_of_lt fits] at low
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show value.val < 2 ^ 129 from by
    have := value.isLt
    omega)]
  exact low.symm

#print axioms paidLeafFirst
#print axioms paidLeafNode
#print axioms paidNodeAt_of_record
#print axioms leaf_node_of_low
end
end Uniform2752.Reader.PaidCylinder

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf
open CappedWriter (size)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2754.Images (Bank)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.PaidCylinder (paidLeafFirst paidLeafNode)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

noncomputable section
set_option autoImplicit false

variable {J Z R : Type} [Fintype Z] [DecidableEq J] [Fintype R] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {D : Finset Query} [MemberTab (Member F T a D R) D]
    (hb : Bank.book ⊆ D) (input : Input legacy2752.sizes .sign) (u : Member F T a D R)

def linkedLeafFirst : ℕ → ℕ → ℕ → ℕ → Option Query :=
  paidLeafFirst hb input (MemberTab.tab u)

def linkedLeafNode : ℕ → ℕ → ℕ → Option (BitVec 129) :=
  paidLeafNode hb input (MemberTab.tab u)

#print axioms linkedLeafFirst
#print axioms linkedLeafNode
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
