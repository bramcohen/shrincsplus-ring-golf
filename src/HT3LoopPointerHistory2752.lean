import HT3LoopTurn2752
import HT3LoopRecordLinks2752

/-! Classify each occupied link word as an unchanged original or the
pair of child pointers loaded by a recorded comparison. Keep an exact
upper bound on all pointers including the final filter input. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopCombine (loc)
open TopHash (start slot)
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1650000

variable {im : Image} {b : Word} {s t u v : MachineState} {g : Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256}

open TopBatch.Next (Action Frame)
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {src : MachineState} {zs : Items}

def PairLinks (g : Layout) (s : MachineState) (v : Word) : Prop :=
  (∃ i < g.m, extractWord32 v 0 = (w (read s (g.row i))).truncate 32) ∧
  (∃ j < g.n, extractWord32 v 1 = (w (read s (g.col j))).truncate 32)

structure LinkedPrefix (g : Layout) (src s : MachineState) (n : Nat) (xs : Items) : Prop where
  count : g.r ≤ n ∧ n ≤ g.r+g.cap
  located : ∀ q ∈ xs.map Prod.fst, ∃ k < n, q = g.a+32*k
  links : ∀ k < n, (k < g.r ∧ s.getMem (linkWord g k) = src.getMem (linkWord g k)) ∨
    PairLinks g src (s.getMem (linkWord g k))

def ChildReads (g : Layout) (src s : MachineState) : Prop :=
  ∀ q, Valid q → g.d+4*g.cap ≤ q → read s q = read src q

def AtRequest (g : Layout) (src s : MachineState) (b : Word) : Prop :=
  s.pc = loc b 240 →
    (∃ i < g.m, s.getReg .x17 = w (read src (g.row i))) ∧
    (∃ j < g.n, s.getReg .x18 = w (read src (g.col j)))

theorem link_bounds (h : Bounds g p m) (lt : k < g.r+g.cap) :
    (linkWord g k).toNat = g.a+32*k+16 ∧
    (linkWord g k).toNat%8 = 0 ∧ (linkWord g k).toNat+8 ≤ g.d := by
  have := h.space
  have := h.aligned.2
  have := g.array.2
  have width : (16 : Word).toNat = 16 := rfl
  have pos : (w (g.a+32*k)).toNat = g.a+32*k := small (by omega)
  rw [linkWord,BitVec.toNat_add_of_lt (by omega),pos,width]
  omega

private theorem link_same (h : Bounds g p m) (lt : k < g.r+g.cap) (f : Frame g s t) :
    t.getMem (linkWord g k) = s.getMem (linkWord g k) := by
  obtain ⟨pos,al,hi⟩ := link_bounds h lt
  have := g.array.2
  have := g.frame.2.2
  have := g.children.2
  refine mem_of_halves ⟨al,by omega⟩ ?_ ?_
  all_goals exact f _ ⟨by omega,by omega⟩ (by omega) (by omega)

private theorem ChildReads.move (rows : ChildReads g src s) (h : Bounds g p m)
    (f : Keep g s t) : ChildReads g src t := by
  have := h.parent.1
  have := h.parent.2.2
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  intro q ok lo
  exact (f q ok (by omega) (by omega) (by omega) (.inr lo)).trans (rows q ok lo)

private theorem request (turn : TopBatch.Next.Turn b g s u xs ys i j k)
    (live : Live g p m n s xs i j) (rows : ChildReads g src s) : AtRequest g src u b := by
  intro pc
  cases turn.dest with
  | again here =>
    exact absurd ((BitVec.add_right_inj b).mp (pc.symm.trans here)) (by decide)
  | filter here =>
    exact absurd ((BitVec.add_right_inj b).mp (pc.symm.trans here)) (by decide)
  | matched _ lt _ l r =>
    have left := live.cur.row
    refine ⟨⟨i,left,?_⟩,⟨j,lt,?_⟩⟩
    · obtain ⟨al,lo,hi⟩ := g.left
      unfold TopBatch.Next.Layout.row at l ⊢
      rw [l,rows _ ⟨by omega,by omega⟩ (by omega)]
    · obtain ⟨al,lo,hi⟩ := g.right
      unfold TopBatch.Next.Layout.col at r ⊢
      rw [r,rows _ ⟨by omega,by omega⟩ (by omega)]

private theorem LinkedPrefix.turn (a : LinkedPrefix g src s n xs) (h : Bounds g p m)
    (action : Action g s xs i j ys k) (f : Frame g s t) : LinkedPrefix g src t n ys := by
  refine ⟨a.count,?_,?_⟩
  · cases action with
    | @reuse _ k _ _ lt _ _ =>
      intro q mem
      rw [TopBatch.Next.extend,TopBatch.singleton,List.map_append,List.mem_append] at mem
      rcases mem with old|new
      · exact a.located q old
      exact ⟨k,lt_of_lt_of_le lt a.count.1,by simpa using new⟩
    | _ => exact a.located
  · intro l lt
    rw [link_same h (lt_of_lt_of_le lt a.count.2) f]
    exact a.links l lt

private theorem LinkedPrefix.append (r : LinkedPrefix g src s n xs) (h : Bounds g p m)
    (live : Live g p m n s xs i j) (out : Matched.Appended b s u a n m)
    (picked : AtRequest g src s b) (pc : s.pc = loc b 240) :
    LinkedPrefix g src u (n+1) (refresh u xs (g.a+32*n)) := by
  obtain ⟨prior,l,rgt⟩ := live.append_links h out
  have := live.cur.room
  have := live.limit
  have := r.count.1
  refine ⟨⟨by omega,by omega⟩,?_,?_⟩
  · intro q mem
    rw [refresh_pointers,List.mem_append] at mem
    rcases mem with old|new
    · obtain ⟨k,lt,eq⟩ := r.located q old
      exact ⟨k,by omega,eq⟩
    exact ⟨n,by omega,by simpa using new⟩
  · intro k lt
    by_cases old : k < n
    · rw [prior k old]
      exact r.links k old
    have eq : k = n := by omega
    subst k
    obtain ⟨⟨i,hi,left⟩,⟨j,hj,right⟩⟩ := picked pc
    exact .inr ⟨⟨i,hi,by rw [l,left]⟩,⟨j,hj,by rw [rgt,right]⟩⟩

theorem History.linked (tr : History im b g p m n s xs t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) (rows : ChildReads g src s)
    (r : LinkedPrefix g src s n xs) (picked : AtRequest g src s b) :
    LinkedPrefix g src t (n+c.blocks) ys := by
  induction tr with
  | finish _ _ _ _ done =>
    refine ⟨r.count,r.located,?_⟩
    intro k lt
    have := g.frame.2.2
    have := g.children.2
    obtain ⟨pos,_,hi⟩ := link_bounds h (lt_of_lt_of_le lt r.count.2)
    rw [done.mem _ (by omega) (.inl hi)]
    exact r.links _ lt
  | turn pc live run act rest ih =>
    obtain ⟨_,_,turn⟩ := turn_replay code pc live run act rest
    simp only [ExecCost.add,Nat.zero_add]
    exact ih (rows.move h (ordinary turn.frame)) (r.turn h act turn.frame) (request turn live rows)
  | insert pc live _ _ _ _ saved _ _ ih =>
    simp only [ExecCost.add,Nat.zero_add,← Nat.add_assoc]
    refine ih (rows.move h (unchanged h live saved).1) (r.append h live saved picked pc) ?_
    intro neq
    have eq := saved.pc
    split at eq <;> exact absurd ((BitVec.add_right_inj b).mp (neq.symm.trans eq)) (by decide)

#print axioms link_bounds
#print axioms History.linked
end Alias29.U2752.HT3.Loop
