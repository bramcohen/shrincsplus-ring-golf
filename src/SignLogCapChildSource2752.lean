import SignLogCapChildLists2752
import SignLogMenuSeek2752
import SignLogCapMenuScope2752
import SignLogCapChildProgress2752
import SignLogCapOwnerStart2752
import SignLogCapOwnerClose2752
import SignPathGaps
import SignLogCapChildRootHit2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (decoded)
open Lazy (count sameTag)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep TreeModel lowBits)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (tipValue)
variable {Q : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel} {z : Q → Ans}
noncomputable section

def physicalLists (tree : Nat → TreeModel Q RowLabel) (z : Q → Ans) (j : Nat) :=
  ((tree j).evalPhys z).getD []

def labelsOf (lists : Nat → List RowLabel) (j r : Nat) :=
  ((lists j)[r]?).getD (Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded 0)


def JoinAt (h : Height) (g : Hash) (pos : Word) (tree : Nat → TreeModel Q RowLabel)
    (z : Q → Ans) (j : Nat) :=
  ∃ (old : Nat) (le : old ≤ (childLayout h).cap j)
    (dis : Disjoint (tree (2*j)).region (tree (2*j+1)).region)
    (pkt : RowLabel × RowLabel ↪ Q)
    (away : Disjoint ((tree (2*j)).region ∪ (tree (2*j+1)).region) (Set.range pkt))
    (dec : Ans → RowLabel)
    (low : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b),
    tree j = TreeModel.joinNode (sameTag (rowTag h j)) old ((childLayout h).cap j) le
      (tree (2*j)) (tree (2*j+1)) dis pkt away dec low ∧
    ∀ pair, dec (z (pkt pair)) = joinValue g (joinHeader h.value.toNat j.log2 j) pos pair

structure RowModel (h : Height) (g : Hash) (entry : MachineState) (pos : Word)
    (tree : Nat → TreeModel Q RowLabel) (z : Q → Ans) : Prop where
  inner : ∀ j, 2 ≤ j → j < h.count → JoinAt h g pos tree z j
  leaves : ∀ j, h.count ≤ j → j < 2*h.count → (tree j).newCap ≤ (childLayout h).cap j
  tip : ∀ j, h.count ≤ j → j < 2*h.count → ∀ xs : List RowLabel, (tree j).evalPhys z = some xs →
    ∀ n (live : n < xs.length),
      tipValue g entry (j-h.count) (selectByte entry n 0) (selectByte entry n 1) = xs[n]

theorem JoinAt.invert (a : JoinAt h g pos tree z j) {xs : List RowLabel}
    (ok : (tree j).evalPhys z = some xs) :
    (tree (2*j)).evalPhys z = some (physicalLists tree z (2*j)) ∧
    (tree (2*j+1)).evalPhys z = some (physicalLists tree z (2*j+1)) ∧
    xs.length ≤ (childLayout h).cap j ∧
    xs = ((disc (sameTag (rowTag h j)) (physicalLists tree z (2*j)) (physicalLists tree z (2*j+1))
      (stopStep (physicalLists tree z (2*j)) (physicalLists tree z (2*j+1)))).take
        ((childLayout h).cap j)).map (joinValue g (joinHeader h.value.toNat j.log2 j) pos) := by
  obtain ⟨old,le,dis,pkt,away,dec,low,shape,packet⟩ := a
  rw [shape] at ok
  obtain ⟨ls,rs,left,right,_,_,_,_,_,_,_,eq,_,_,bound,_⟩ :=
    TreeModel.joinNode_descendant _ old _ le _ _ dis pkt away dec low z ok
  have l : physicalLists tree z (2*j) = ls := by rw [physicalLists,left]; rfl
  have r : physicalLists tree z (2*j+1) = rs := by rw [physicalLists,right]; rfl
  rw [l,r]
  exact ⟨left,right,bound,by simpa only [packet] using eq⟩

end
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.Shortage (Ans)
variable {Q : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel} {z : Q → Ans}
noncomputable section

theorem RowModel.descend (a : RowModel h g entry pos tree z)
    (left : ∃ xs, (tree 2).evalPhys z = some xs)
    (right : ∃ xs, (tree 3).evalPhys z = some xs)
    (lo : 2 ≤ j) (hi : j < 2*h.count) :
    (tree j).evalPhys z = some (physicalLists tree z j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases base : j < 4
    · have ok : ∃ xs, (tree j).evalPhys z = some xs := by
        rcases show j = 2 ∨ j = 3 by omega with rfl|rfl <;> assumption
      obtain ⟨xs,eq⟩ := ok
      rw [physicalLists,eq]
      rfl
    have pl : 2 ≤ j/2 := by omega
    have ph : j/2 < h.count := by omega
    have parent := ih (j/2) (by omega) pl (by omega)
    obtain ⟨l,r,_⟩ := (a.inner _ pl ph).invert parent
    rcases show 2*(j/2) = j ∨ 2*(j/2)+1 = j by omega with even|odd
    · rw [even] at l
      exact l
    · rw [odd] at r
      exact r

theorem RowModel.successful (a : RowModel h g entry pos tree z)
    (left : ∃ xs, (tree 2).evalPhys z = some xs)
    (right : ∃ xs, (tree 3).evalPhys z = some xs) :
    Successful h g entry pos (physicalLists tree z) (labelsOf (physicalLists tree z)) := by
  have ok := fun i lo hi => a.descend left right (j := i) lo hi
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i _ _ n x found
    rw [labelsOf,found]
    rfl
  · intro i lo hi
    exact ((tree i).phys_spec z _ (ok i lo hi)).1
  · intro i lo hi
    by_cases leaf : h.count ≤ i
    · exact ((tree i).phys_spec z _ (ok i lo hi)).2.2.trans (a.leaves i leaf hi)
    · exact ((a.inner i lo (by omega)).invert (ok i lo hi)).2.2.1
  · intro i lo hi
    exact ((a.inner i lo hi).invert (ok i lo (by omega))).2.2.2
  · intro i leaf hi
    have count : 2 ≤ h.count := by cases h <;> decide
    exact a.tip i leaf hi _ (ok i (by omega) hi)

theorem RowModel.ofRoot {V : Type} (a : RowModel h g entry pos tree z)
    (M : RootModel Q V 0) (good : (M.rootOf z).Good 0)
    (left : (tree 2).evalPhys z = (M.left.evalPhys z).map (List.map M.toLabel))
    (right : (tree 3).evalPhys z = (M.right.evalPhys z).map (List.map M.toLabel)) :
    ∃ ls rs, M.left.evalPhys z = some ls ∧ M.right.evalPhys z = some rs ∧
      physicalLists tree z 2 = ls.map M.toLabel ∧ physicalLists tree z 3 = rs.map M.toLabel ∧
      Successful h g entry pos (physicalLists tree z) (labelsOf (physicalLists tree z)) := by
  obtain ⟨ls,rs,l,r,_⟩ := M.good_descendants z good
  rw [l] at left
  rw [r] at right
  change (tree 2).evalPhys z = some (ls.map M.toLabel) at left
  change (tree 3).evalPhys z = some (rs.map M.toLabel) at right
  exact ⟨ls,rs,l,r,by rw [physicalLists,left]; rfl,by rw [physicalLists,right]; rfl,
    a.successful ⟨_,left⟩ ⟨_,right⟩⟩

end
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.SignerLog.Scan.TargetStages (SelectedMenu SearchStart search_start)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (cacheAtSeek)

variable {u : MachineState}

theorem searchDepth (a : SearchStart h s t) : t.getMem 4376 = h.value := by
  obtain ⟨v,⟨_,_,sel⟩,out⟩ := a.tree
  obtain ⟨w,tree,_,_,_,_,mem⟩ := out.tree
  exact (tree.frame 4376 (by unfold OutsideTree; decide) (by unfold Beyond; decide)).trans
    ((mem 4376 (by decide)).trans sel.depth)

theorem searchRunning (g : Hash) (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (par : Menu.Parameters s) (sel : SelectedMenu h s u) :
    ∃ t, Steps SignerLog.image u (h.total+390) (h.total+390) t ∧
      SearchStart h s t ∧ t.pc = h.seek ∧ t.getReg .x4 = framePtr 1 ∧
      t.getReg .x3 = 0x100000 ∧ Running h g t lists v (fun _ => True) t (fun _ => 0) ∧
      (Successful h g t (t.getMem 4320) lists v → Signer.OwnerMenu.Choices t →
        Inputs h g t lists v) := by
  have original := sel
  obtain ⟨_,_,start⟩ := sel
  obtain ⟨t,run,out,w,pc,steps,tree,stack,pos⟩ :=
    dispatchInstalled start.pc start.stack start.depth
  have a := search_start par original out
  have depth := searchDepth a
  have ready := tree.childReady stack pos
  refine ⟨t,run,a,tree.seek.pc,tree.seek.node,tree.seek.ctrl,?_,?_⟩
  · exact ⟨tree.frames pc steps,fun _ lo hi _ => tree.paused lo hi,
      ready,fun _ _ => rfl,cacheAtSeek a.ready depth g,tree.seek.root,tree.seek.pass,tree.seek.twin⟩
  · exact fun inputs choices =>
      ⟨inputs,choices,depth,a.ready.parameters.table,a.ready.parameters.digits⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogCap.OwnerStart (Start)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (cacheAtSeek)
open Attached.Route (height)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)

variable {z tr : MachineState} {mark : Mark} {fs : History Place} {p : Place}

theorem startRunning (a : Start z tr g mark fs i j p s t)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) :
    t.pc = (height p).seek ∧ t.getReg .x4 = framePtr 1 ∧ t.getReg .x3 = 0x100000 ∧
    Running (height p) g t lists v (fun _ => True) t (fun _ => 0) ∧
    (Successful (height p) g t (t.getMem 4320) lists v → Signer.OwnerMenu.Choices t →
        Inputs (height p) g t lists v) := by
  obtain ⟨w,pc,stack,_,pos,tree,run⟩ := a.installed
  have d := searchDepth a.search
  have seek := a.search.ready
  exact ⟨tree.seek.pc,tree.seek.node,tree.seek.ctrl,
    ⟨tree.frames pc run,fun _ lo hi _ => tree.paused lo hi,
      tree.childReady stack pos,fun _ _ => rfl,cacheAtSeek seek d g,
      tree.seek.root,tree.seek.pass,tree.seek.twin⟩,
    fun ok c => ⟨ok,c,d,seek.parameters.table,seek.parameters.digits⟩⟩

theorem startModel {Q V : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel}
    {answers : Q → Alias29.Shortage.Ans} (a : Start z tr g mark fs i j p s t)
    (model : RowModel (height p) g t (t.getMem 4320) tree answers)
    (M : RootModel Q V 0) (good : (M.rootOf answers).Good 0)
    (left : (tree 2).evalPhys answers = (M.left.evalPhys answers).map (List.map M.toLabel))
    (right : (tree 3).evalPhys answers = (M.right.evalPhys answers).map (List.map M.toLabel))
    (choices : Signer.OwnerMenu.Choices t) :
    ∃ rows vals, Running (height p) g t rows vals (fun _ => True) t (fun _ => 0) ∧
      Inputs (height p) g t rows vals ∧
      (∀ xs, M.left.evalPhys answers = some xs → rows 2 = xs.map M.toLabel) ∧
      (∀ ys, M.right.evalPhys answers = some ys → rows 3 = ys.map M.toLabel) := by
  obtain ⟨ls,rs,l,r,bl,br,ok⟩ := model.ofRoot M good left right
  obtain ⟨_,_,_,run,inputs⟩ := startRunning a (physicalLists tree answers)
    (labelsOf (physicalLists tree answers))
  refine ⟨_,_,run,inputs ok choices,?_,?_⟩
  · intro xs eq
    have := Option.some.inj (eq.symm.trans l)
    rw [this,bl]
  · intro ys eq
    have := Option.some.inj (eq.symm.trans r)
    rw [this,br]
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Attached.Route (height owner_cursor)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)

variable {z tr : MachineState} {mark : Mark} {fs : History Place} {p : Place}

theorem sourceFields (src : Source z tr g mark fs i j p s)
    (a : Start z tr g mark fs i j p s t) :
    t.getMem 0x1908 = HT3.dst (PathWire.ownerStart (PathWire.profile p)) ∧
    t.getMem 4376 = (height p).value ∧ PathData.Table t := by
  obtain ⟨_,_,_,_,_,_,_,ring,_⟩ := src
  have r := a.search.ready
  refine ⟨?_,(r.fields 4376 (by decide) (by decide)).trans ring.height,?_⟩
  · rw [r.saved _ (by decide) (by decide) (by decide),ring.cursor,owner_cursor]
  · exact ring.table.transfer fun x lo _ => r.retry x (.inr (by omega))

theorem sourceModel {Q V : Type} [DecidableEq Q] {tree : Nat → TreeModel Q RowLabel}
    {answers : Q → Alias29.Shortage.Ans}
    (src : Source z tr g mark fs i j p s) (a : Start z tr g mark fs i j p s t)
    (model : RowModel (height p) g t (t.getMem 4320) tree answers)
    (M : RootModel Q V 0) (good : (M.rootOf answers).Good 0)
    (left : (tree 2).evalPhys answers = (M.left.evalPhys answers).map (List.map M.toLabel))
    (right : (tree 3).evalPhys answers = (M.right.evalPhys answers).map (List.map M.toLabel))
    (choices : Signer.OwnerMenu.Choices t) :
    t.pc = (height p).seek ∧ t.getReg .x4 = framePtr 1 ∧ t.getReg .x3 = 0x100000 ∧
    t.getMem 0x1908 = HT3.dst (PathWire.ownerStart (PathWire.profile p)) ∧
    t.getMem 4376 = (height p).value ∧ PathData.Table t ∧
    ∃ rows vals, Running (height p) g t rows vals (fun _ => True) t (fun _ => 0) ∧
      Inputs (height p) g t rows vals ∧
      (∀ xs, M.left.evalPhys answers = some xs → rows 2 = xs.map M.toLabel) ∧
      (∀ ys, M.right.evalPhys answers = some ys → rows 3 = ys.map M.toLabel) := by
  obtain ⟨cursor,depth,table⟩ := sourceFields src a
  obtain ⟨_,_,_,_,_,ready,_⟩ := a.installed
  exact ⟨ready.seek.pc,ready.seek.node,ready.seek.ctrl,cursor,depth,table,
    startModel a model M good left right choices⟩
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
