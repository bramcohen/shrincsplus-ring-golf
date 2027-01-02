import Uniform2752NonceBuilderChains
import Uniform2752JoinLeafDetLeaf
import SignLogRetainedSaved2752

/-! Actual physical builders at common reference leaves. See ReaderBuilderAcross2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.Images.FieldTree (Node joinAns startOf chainNodeOf)
open Alias29.Images.Tree (htN seed128)
open Alias29.U2754.Images (RawTable)
open Alias29.U2752.LogHeap.Logical (leaves source)
open LowerLeaf (ResultLeaf Dispatched chains rounds slot mark_nat slot_lt buf_range
  difference chosen digits seedWords leaf_entry)
open Uniform2752.Reader.PlaceLayers
  (treesL leafL chainsL chainL stepL cls cls_step idxL allTrees)
open Uniform2752.Reader.Program (queryList)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (Listed mixed Scheduled CoeffAt refCo leafListed physicalCoefficients)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {l : Layer} {s t : MachineState} {h H : Hash} {r : RawTable}
  {sk : SecretKey} {tree : Word} {f d j : ℕ}

namespace BuilderReplay

def reference (r : RawTable) (H : Hash) (l : Layer) (tree : Word) (f : ℕ) :=
  let x := mixed r H
  let co := refCo x (LowerLeaf.layer l) tree.toNat f
  evalWithAnswerFn x (block l tree f co 0 [])

private theorem marks_last_packet (x : Hash)
    (ht : tree.toNat < treesL (LowerLeaf.layer l)) (hf : f < htN (LowerLeaf.layer l))
    (hd : d < chains l) (es : List Node) (m k : ℕ) (X : Node)
    (steps : rounds l - k = m+1) (listed : Listed x (run l tree f d es k X)) :
    ∃ q, q ∈ queryList x (allTrees 0) ∧
      cls q = some (idxL (LowerLeaf.layer l) tree.toNat f d (rounds l - 1)) ∧
      (marks x l tree f d es k X).getLastD 0 = chainNodeOf (x q) := by
  induction m using Nat.strong_induction_on generalizing k X with
  | h m ih =>
    have hk : k < rounds l := by omega
    let q := stepL (LowerLeaf.layer l) tree.toNat f d k es X
    let Y := chainNodeOf (x q)
    have trace := listed
    unfold run at trace
    rw [steps, chainL] at trace
    obtain ⟨first,rest⟩ := trace.parts
    have seen : q ∈ queryList x (allTrees 0) := first q (by change q ∈ [q]; simp)
    have remaining : rounds l - (k+1) = m := by omega
    have tail : Listed x (run l tree f d es (k+1) Y) := by
      unfold run
      rw [remaining]
      exact rest.parts.1
    have last : (marks x l tree f d es k X).getLastD 0 =
        (marks x l tree f d es (k+1) Y).getLastD 0 := by
      obtain ⟨xs,eq⟩ := starts x l tree f d es (k+1) Y
      rw [more hk]
      change (X :: marks x l tree f d es (k+1) Y).getLastD 0 = _
      rw [eq] <;> rfl
    by_cases done : m = 0
    · have hc : d < chainsL (LowerLeaf.layer l) := by
        unfold chainsL
        rw [builderPlain]
        exact hd
      have valid : k+1 < Uniform2752.Reader.PlaceLayers.widthL (LowerLeaf.layer l) d := by
        rw [builderWidth]
        omega
      have tag := cls_step (LowerLeaf.layer l) tree.toNat f d k es X
        (by cases l <;> decide) ht hf hc valid
      have terminal : k = rounds l - 1 := by omega
      refine ⟨q,seen,?_,?_⟩
      · exact tag.trans (congrArg some
          (congrArg (idxL (LowerLeaf.layer l) tree.toNat f d) terminal))
      · rw [last, marks, run, remaining, done] <;> rfl
    · have next : rounds l - (k+1) = (m-1)+1 := by omega
      obtain ⟨q',mem,tag,reply⟩ := ih (m-1) (by omega) (k := k+1) (X := Y) next tail
      exact ⟨q',mem,tag,last.trans reply⟩

private theorem block_last_packet (x : Hash) (co : List ℕ)
    (ht : tree.toNat < treesL (LowerLeaf.layer l)) (hf : f < htN (LowerLeaf.layer l))
    (d gap : ℕ) (es : List Node) (valid : d+gap < chains l)
    (listed : Listed x (block l tree f co d es)) :
    ∃ q, q ∈ queryList x (allTrees 0) ∧
      cls q = some (idxL (LowerLeaf.layer l) tree.toNat f (d+gap) (rounds l - 1)) ∧
      ((evalWithAnswerFn x (block l tree f co d es)).getD gap []).getLastD 0 = chainNodeOf (x q) := by
  induction gap generalizing d es with
  | zero =>
    have hd : d < chains l := by omega
    obtain ⟨runListed,_,eq⟩ := blockStep listed hd
    rw [eq, List.getD_cons_zero, Nat.add_zero]
    have steps : rounds l - 0 = (rounds l - 1)+1 := by
      have positive : 0 < rounds l := by cases l <;> decide
      omega
    exact marks_last_packet x ht hf hd es (rounds l - 1) 0 (startOf co f d) steps runListed
  | succ gap ih =>
    have hd : d < chains l := by omega
    obtain ⟨_,tail,eq⟩ := blockStep listed hd
    rw [eq, List.getD_cons_succ, show d+(gap+1) = d+1+gap by omega]
    exact ih (d+1) _ (by omega) tail

theorem reference_last_packet (r : RawTable) (H : Hash)
    (ht : tree.toNat < treesL (LowerLeaf.layer l)) (hf : f < leaves l) (hd : d < chains l) :
    ∃ q, q ∈ queryList (mixed r H) (allTrees 0) ∧
      cls q = some (idxL (LowerLeaf.layer l) tree.toNat f d (rounds l - 1)) ∧
      ((reference r H l tree f).getD d []).getLastD 0 = chainNodeOf (mixed r H q) := by
  have limit : f < htN (LowerLeaf.layer l) := by
    rw [show htN (LowerLeaf.layer l) = leaves l by cases l <;> rfl]
    exact hf
  have listed := leafListed (mixed r H) (by cases l <;> decide : LowerLeaf.layer l < 4) ht limit
  unfold leafL chainsL at listed
  rw [builderPlain] at listed
  simpa only [Nat.zero_add] using block_last_packet (mixed r H) _ ht limit 0 d [] (by omega)
    (by simpa only [block, Nat.sub_zero] using listed)

theorem leafFacts (co : CoeffAt sk r h) (sched : Scheduled r H h)
    (ht : tree.toNat < treesL (LowerLeaf.layer l)) (hf : f < leaves l)
    (q : ResultLeaf l h s t (seed128 sk) tree (f/12) (f%12)) :
    ∃ v, Dispatched l v t (f/12) (f%12) ∧ ∀ d, d < chains l →
      let m := (reference r H l tree f).getD d []
      EndRead v d (m.getLastD 0) ∧
        (difference l s = 0 → ∀ j, j ≤ rounds l → MarkRead l t (slot l d j) (m.getD j 0)) := by
  obtain ⟨u,v,st,mem,offset,first,path,out⟩ := q.traceAt
  have cs : LeafPoly.Coefficients u (digits l (f/12))
      (joinAns (LowerLeaf.replies h l (seed128 sk) tree (f/12))) := by
    have same : LeafPoly.words u = LeafPoly.words s := by
      unfold LeafPoly.words MachineState.getMem
      rw [mem]
    unfold LeafPoly.Coefficients
    rw [same]
    exact q.enter.values
  have leaf : u.getReg .x4 = BitVec.ofNat 64 f := by
    rw [leaf_entry q.enter.pc st .x4 (by decide),q.enter.leaf,Nat.div_add_mod]
  have idx : u.getMem 0x2008 = tree := by
    have eq : u.getMem 0x2008 = s.getMem 0x2008 := by unfold MachineState.getMem; rw [mem]
    exact eq.trans q.enter.index
  have hn : digits l (f/12) ≤ 25 := by unfold digits LowerLeaf.size; omega
  have limit : f < htN (LowerLeaf.layer l) := by
    rw [show htN (LowerLeaf.layer l) = leaves l by cases l <;> rfl]
    exact hf
  have listed := leafListed (mixed r H) (by cases l <;> decide : LowerLeaf.layer l < 4) ht limit
  unfold leafL chainsL at listed
  rw [builderPlain] at listed
  have p : InputsAt tree f (digits l (f/12))
      (joinAns (LowerLeaf.replies h l (seed128 sk) tree (f/12))) 0 [] u :=
    ⟨rfl,fun _ hj => (Nat.not_lt_zero _ hj).elim,cs,leaf,offset,idx⟩
  have all := via sched ht limit hn (physicalCoefficients (H := H) co ht hf) path first p listed
  refine ⟨v,out,?_⟩
  intro d hd
  obtain ⟨ep,read⟩ := all d (Nat.zero_le _) hd
  refine ⟨ep,?_⟩
  intro hit j hj
  apply (read hit j hj).move
  intro off bound
  apply out.output.outside (LowerLeaf.small_f q.bound)
  rw [mark_nat l (slot_lt hd hj) off bound]
  have := buf_range l
  omega

end BuilderReplay
open BuilderReplay (reference leafFacts)

theorem builderAcross {l : Layer} {s t u v : MachineState}
    {h g H : Hash} {qs rs : List Query} {r : RawTable} {sk tk : SecretKey}
    (a : Builder h l s t qs) (b : Builder g l u v rs)
    (sa : seedWords s = seed128 sk) (sb : seedWords u = seed128 tk)
    (tree : s.getReg .x11 = u.getReg .x11)
    (bound : (s.getReg .x11).toNat < treesL (LowerLeaf.layer l))
    (co : CoeffAt sk r h) (co' : CoeffAt tk r g)
    (ha : Scheduled r H h) (hb : Scheduled r H g) :
    ∀ f, f < leaves l → ∀ k, k < 9 →
      t.getMem (source f k) = v.getMem (source f k) := by
  intro f hf k hk
  obtain ⟨_,_,left,wa⟩ := a.sourceResult hf
  obtain ⟨_,_,right,wb⟩ := b.sourceResult hf
  rw [sa] at left
  rw [sb,← tree] at right
  obtain ⟨_,da,ea⟩ := leafFacts co ha bound hf left
  obtain ⟨_,db,eb⟩ := leafFacts co' hb bound hf right
  rw [wa k hk,wb k hk,da.output.words k hk,db.output.words k hk]
  obtain ⟨c,hc,eq⟩ := LowerLeaf.source_off (l := l) k hk
  rw [eq]
  have hd : LowerLeaf.plain l + 6 + k/3 < chains l := by unfold chains; omega
  have p := (ea _ hd).1
  have q := (eb _ hd).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · rw [BitVec.add_zero,p.low,q.low]
  · rw [p.middle,q.middle]
  · rw [p.high,q.high]

theorem Builder.referenceMark {qs : List Query} (b : Builder h l s t qs)
    (seed : seedWords s = seed128 sk) (co : CoeffAt sk r h) (sched : Scheduled r H h)
    (bound : (s.getReg .x11).toNat < treesL (LowerLeaf.layer l))
    (hf : f < leaves l) (selected : (s.getMem (chosen l)).toNat = f)
    (hd : d < chains l) (hj : j ≤ rounds l) :
    MarkRead l t (slot l d j) (((reference r H l (s.getReg .x11) f).getD d []).getD j 0) := by
  have valid : f < LowerLeaf.count l := by
    rw [show LowerLeaf.count l = leaves l by cases l <;> rfl]
    exact hf
  obtain ⟨u,enter,built⟩ := b.cut
  obtain ⟨v,base,eq⟩ := built.origin
  obtain ⟨a,b,_,leaf,_,choice,_,keep⟩ := base.visit valid
  change a.getMem (chosen l) = u.getMem (chosen l) at choice
  rw [enter.mem (chosen l) (by cases l <;> decide) (by cases l <;> decide)] at choice
  have hit := LowerLeaf.All.selected leaf.enter (by rw [choice,selected,Nat.div_add_mod])
  change ResultLeaf l h a b (u.getMem 24 ++ u.getMem 16) (u.getReg .x11) (f/12) (f%12) at leaf
  rw [enter.mem 24 (by decide) (by decide),enter.mem 16 (by decide) (by decide),
    enter.kept .x11 (by decide)] at leaf
  change ResultLeaf l h a b (seedWords s) (s.getReg .x11) (f/12) (f%12) at leaf
  rw [seed] at leaf
  obtain ⟨_,_,facts⟩ := leafFacts co sched bound hf leaf
  rw [eq]
  apply ((facts d hd).2 hit j hj).move
  intro off ho
  apply keep hit
  all_goals
    rw [mark_nat l (slot_lt hd hj) off ho,show LowerLeaf.bufferBase l = LowerLeaf.buf l from rfl]
    omega

#print axioms BuilderReplay.reference
#print axioms BuilderReplay.reference_last_packet
#print axioms BuilderReplay.leafFacts
#print axioms builderAcross
#print axioms Builder.referenceMark
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
