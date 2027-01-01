import Uniform2752NonceBuilderPacket

/-! All actual saved nodes, including the endpoint. See ReaderBuilderRounds2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.BuilderReplay
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan.Attached (Layer)
open LowerLeaf (chains rounds slot mark_nat slot_lt buf_range earlierMark ViaMarks Body)
open LeafMark (live)
open Alias29.Images.FieldTree (Node chainNodeOf)
open Alias29.Images.Tree (htN)
open Alias29.U2754.Images (RawTable)
open Uniform2752.Reader.PlaceLayers (chainL stepL treesL chainsL)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (Listed mixed Scheduled)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

def run (l : Layer) (tree : Word) (f d : ℕ) (es : List Node) (k : ℕ) (X : Node) :=
  chainL (LowerLeaf.layer l) tree.toNat f d es k (rounds l-k) X

def marks (x : Hash) (l : Layer) (tree : Word) (f d : ℕ) (es : List Node) (k : ℕ) (X : Node) :=
  evalWithAnswerFn x (run l tree f d es k X)

variable {h H x : Hash} {r : RawTable} {s t : MachineState} {l : Layer}
    {k f d : ℕ} {tree flag : Word} {es : List Node} {X : Node}

theorem more (hk : k < rounds l) :
    marks x l tree f d es k X = X :: marks x l tree f d es (k+1)
      (chainNodeOf (x (stepL (LowerLeaf.layer l) tree.toNat f d k es X))) := by
  unfold marks run
  rw [show rounds l-k = rounds l-(k+1)+1 by omega,chainL,
    evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  all_goals rfl

theorem starts (x : Hash) (l : Layer) (tree : Word) (f d : ℕ) (es : List Node) (k : ℕ)
    (X : Node) : ∃ xs, marks x l tree f d es k X = X :: xs := by
  by_cases hk : k < rounds l
  · exact ⟨_,more hk⟩
  · refine ⟨[],?_⟩
    unfold marks run
    rw [Nat.sub_eq_zero_of_le (by omega : rounds l ≤ k)]
    rfl

theorem viaMarks (sched : Scheduled r H h) (ht : tree.toNat < treesL (LowerLeaf.layer l))
    (hf : f < htN (LowerLeaf.layer l)) (hd : d < chains l)
    (path : ViaMarks l h flag d k s t) (p : PacketAt l tree f d es s) (a : live s X)
    (listed : Listed (mixed r H) (run l tree f d es k X)) :
    let m := marks (mixed r H) l tree f d es k X
    live t (m.getLastD 0) ∧ m.getD (rounds l-k) 0 = m.getLastD 0 ∧
      (flag = 0 → ∀ j, k ≤ j → j < rounds l →
        MarkRead l t (slot l d j) (m.getD (j-k) 0)) := by
  induction path generalizing X with
  | endAt =>
    dsimp only
    unfold marks run
    rw [Nat.sub_self]
    exact ⟨a,rfl,fun _ _ lo hi => (Nat.not_lt.mpr lo hi).elim⟩
  | @next k s v t e hk turn rest ih =>
    have hc : d < chainsL (LowerLeaf.layer l) := by
      unfold chainsL
      rw [builderPlain]
      exact hd
    have count : rounds l-k = rounds l-(k+1)+1 := by omega
    unfold run at listed
    rw [count] at listed
    obtain ⟨same,tail⟩ := listed.turn sched (by cases l <;> decide) ht hf hc
      (by rw [builderWidth]; omega)
    obtain ⟨p',a'⟩ := p.turn hd e hk a turn
    rw [same] at a'
    let Y := chainNodeOf (mixed r H (stepL (LowerLeaf.layer l) tree.toNat f d k es X))
    let T := marks (mixed r H) l tree f d es (k+1) Y
    obtain ⟨last,eq,cells⟩ := ih (X := Y) p' a' tail
    have drop : (X :: T).getLastD 0 = T.getLastD 0 := by
      obtain ⟨xs,eq⟩ := starts (mixed r H) l tree f d es (k+1) Y
      unfold T
      rw [eq]
      all_goals rfl
    dsimp only
    rw [more hk,drop,count,List.getD_cons_succ]
    refine ⟨last,eq,?_⟩
    intro zero j lo hi
    by_cases atK : j = k
    · subst j
      rw [Nat.sub_self,List.getD_cons_zero]
      subst flag
      obtain ⟨lo,mid,top⟩ := turn.saved rfl
      apply (MarkRead.save a lo mid top).move
      intro off bound
      exact rest.frame _ (earlierMark l (slot_lt hd hk.le) (by unfold slot; omega) off bound)
    · rw [show j-k = j-(k+1)+1 by omega,List.getD_cons_succ]
      exact cells zero j (by omega) hi

theorem body (sched : Scheduled r H h) (ht : tree.toNat < treesL (LowerLeaf.layer l))
    (hf : f < htN (LowerLeaf.layer l)) (hd : d < chains l)
    (q : Body l h flag d s t) (p : PacketAt l tree f d es s) (a : live s X)
    (listed : Listed (mixed r H) (run l tree f d es 0 X)) :
    let m := marks (mixed r H) l tree f d es 0 X
    EndRead t d (m.getLastD 0) ∧
      (flag = 0 → ∀ j, j ≤ rounds l → MarkRead l t (slot l d j) (m.getD j 0)) := by
  intro m
  obtain ⟨u,v,path,_,effect,regs,out⟩ := q.path
  obtain ⟨last,eq,cells⟩ := viaMarks sched ht hf hd path p a listed
  obtain ⟨lo,mid,hi⟩ := FoldRound.Represents.parts last
  refine ⟨⟨out.lo.trans ((regs _ (by decide)).trans lo),
    out.mid.trans ((regs _ (by decide)).trans mid),out.hi.trans ((regs _ (by decide)).trans hi)⟩,?_⟩
  intro zero j hj
  subst flag
  have atV : MarkRead l v (slot l d j) (m.getD j 0) := by
    rcases Nat.eq_or_lt_of_le hj with e|lt
    · subst j
      have endEq : m.getD (rounds l) 0 = m.getLastD 0 := eq
      rw [endEq]
      obtain ⟨x,y,z⟩ := effect.value rfl
      exact MarkRead.save last x y z
    · apply (cells rfl j (Nat.zero_le _) lt).move
      intro off bound
      apply effect.frame
      intro _
      rw [mark_nat l (slot_lt hd hj) off bound]
      unfold slot
      omega
  apply atV.move
  intro off bound
  apply out.bank hd
  rw [mark_nat l (slot_lt hd hj) off bound]
  have := buf_range l
  omega

#print axioms run
#print axioms marks
#print axioms more
#print axioms starts
#print axioms viaMarks
#print axioms body
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.BuilderReplay
