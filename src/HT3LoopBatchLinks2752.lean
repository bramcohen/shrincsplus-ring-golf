import HT3LoopFull2752
import HT3LoopTurn2752

set_option maxRecDepth 8500
set_option maxHeartbeats 1650000
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open TopBatch (Items w small)
open TopHash (start slot)
variable {im : Image} {b : Word} {s t u v : MachineState} {g : Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256}

theorem retainPayload (h : Matched.Table s n m) (out : Matched.Inserted b s t a n m)
    (lt : k < n) (d : Word) (width : d.toNat ≤ 16) :
    t.getMem (Matched.old s k+d) = s.getMem (Matched.old s k+d) := by
  obtain ⟨v,f,done⟩ := out.scan
  obtain ⟨r,data,pos,e⟩ := f.saved
  obtain ⟨y,result,_,mem⟩ := done.scan
  have count := h.count; have hi := h.space.dest.hi
  have lo := h.space.nodeFrame.lo; have before := h.before
  have small : MEMORY_BYTES < 2^64 := by decide
  have atOld := h.old lt
  have top : (24 : Word).toNat = 24 := rfl
  have addr : (Matched.old s k+d).toNat = (start s).toNat+32*k+d.toNat := by
    rw [BitVec.toNat_add_of_lt (by omega),atOld]
  rw [mem _ (by rw [f.frame]; exact ne_of_apply_ne BitVec.toNat (by omega))]
  have orig : v.getMem (Matched.old s k+d) = s.getMem (Matched.old s k+d) := by
    rw [e.mem _ (by rw [pos]; omega),data.mem _ (.inr (by omega))]
  rcases result with ⟨_,_,same⟩ | ⟨l,live,_,_,_,mark⟩
  · rw [same,orig]
  have old := f.layout.slot_bound live; rw [f.cursor] at old
  have newNe : Matched.old s k+d ≠ slot s + 24 := fun eq => by
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at addr; omega
  have oldNe : Matched.old s k+d ≠ TopTwins.slot v l + 24 := fun eq => by
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at addr; omega
  rw [mark,f.record,if_neg newNe,if_neg oldNe,orig]

theorem appendPayload (h : Matched.Table s n m) (out : Matched.Appended b s t a n m)
    (apart : (slot s).toNat+32 ≤ (TopCombine.used s).toNat) (lt : k < n) (d : Word)
    (width : d.toNat ≤ 16) :
    t.getMem (Matched.old s k+d) = s.getMem (Matched.old s k+d) := by
  obtain ⟨u,ins,_,saved⟩ := out.prior
  have count := h.count; have hi := h.space.dest.hi; have before := h.before
  have small : MEMORY_BYTES < 2^64 := by decide
  have atOld := h.old lt
  let q := Matched.old s k+d
  have addr : q.toNat = (start s).toNat+32*k+d.toNat := by
    unfold q; rw [BitVec.toNat_add_of_lt (by omega),atOld]
  have field : q ≠ alignToDword (u.getReg .x4+52) := fun eq => by
    rw [eq,alignToDword_toNat,ins.regs .x4 (by decide),
      BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 52 < 2^64; omega),
      show (52 : Word).toNat = 52 from rfl] at addr; omega
  have arr : q ≠ alignToDword (TopCombine.used u) := fun eq => by
    rw [eq,alignToDword_toNat,(ins.cursors h).1] at addr; omega
  have same : t.getMem q = (TopCombine.inserted u (slot s)).getMem q := congrFun saved.mem q
  rw [TopCombine.inserted,WordMem.setWord32_eq,MachineState.getMem_setMem_ne field,
    WordMem.setWord32_eq,MachineState.getMem_setMem_ne arr] at same
  exact same.trans (retainPayload h ins lt d width)

def linkWord (g : Layout) (k : Nat) := w (g.a+32*k)+16

theorem Live.append_links (live : Live g p m n s xs i j) (h : Bounds g p m)
    (out : Matched.Appended b s t a n m) :
    (∀ k < n, t.getMem (linkWord g k) = s.getMem (linkWord g k)) ∧
    extractWord32 (t.getMem (linkWord g n)) 0 = (s.getReg .x17).truncate 32 ∧
    extractWord32 (t.getMem (linkWord g n)) 1 = (s.getReg .x18).truncate 32 := by
  obtain ⟨table,pos,sep⟩ := live.table h
  have hi := g.array.2
  have apart : (slot s).toNat+32 ≤ (TopCombine.used s).toNat := by
    have := live.cur.valid.2
    rw [pos,live.cur.ready.position,small (by omega),small (by omega)]
    unfold TopBatch.Next.Layout.pos; omega
  have record := (out.fields table apart).1
  have eq : linkWord g n = slot s+16 := by rw [linkWord,pos]
  refine ⟨?_,by rw [eq,record.left],by rw [eq,record.right]⟩
  intro k lt
  have first : start s = w g.a := by
    have := g.frame.2.2; have := g.children.2; have := g.slots.2
    rw [startRead s _ h.aligned.1 (by omega) live.cur.ready.ctl.frame,
      live.cur.ready.data.start]
  rw [show linkWord g k = Matched.old s k+16 by rw [linkWord,Matched.old,first,bv_ofNat_add]]
  exact appendPayload table out apart lt 16 (by decide)
end
section
open TopBatch (Items read Valid w small)
open TopCombine (loc)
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
end
section
open TopBatch (Items small)
open TopCombine (loc)
variable {im : Image} {b : Word} {s t u v : MachineState} {g : Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256}

private theorem start_turn (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (h : Input g p m s) :
    ∃ t, Steps im s (setup g) (setup g) t ∧ t.mem = (TopBatch.completed s g.f).mem ∧
      t.pc ≠ loc b 240 := by
  obtain ⟨u,st,here,ready,_,mem,cur⟩ := TopBatch.Next.load code.batch pc h.initial
  have bound := g.left.2.2
  have test : TopCombine.leftMore u = decide (0 < g.m) := by
    rw [TopCombine.leftMore,cur,ready.ctl.limit,BitVec.ult,TopBatch.Next.Layout.row,
      small (by omega),small (by omega)]
    exact decide_eq_decide.mpr (by omega)
  by_cases live : 0 < g.m
  · obtain ⟨v,init,next,e,_⟩ := TopCombine.begin_right code.batch.combine here
      (by rw [test,decide_eq_true live]) ready.ctl.kidsSpan
    rw [setup,if_pos live]
    exact ⟨v,st.trans init,e.mem.trans mem,fun eq =>
      absurd ((BitVec.add_right_inj b).mp (next.symm.trans eq)) (by decide)⟩
  · have jump := TopCombine.end_left code.batch.combine here (by rw [test,decide_eq_false live])
    rw [setup,if_neg live]
    exact ⟨u.setPC (loc b 351),st.trans jump,mem,fun eq =>
      absurd ((BitVec.add_right_inj b).mp (show loc b 351 = loc b 240 from eq)) (by decide)⟩

theorem Batch.linked (batch : Batch im b g p m s t ys c)
    (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Input g p m s) :
    LinkedPrefix g s t (g.r+c.blocks) ys := by
  obtain ⟨u,_,st,tr,rfl⟩ := batch.trace
  obtain ⟨v,init,mem,startPC⟩ := start_turn code pc h
  have same : u = v := by
    have e := congrArg (evalWithAnswerFn (fun _ => 0)) ((st.execute 0).symm.trans (init.execute 0))
    rw [show Riscv.execute im 0 u = pure _ from rfl,show Riscv.execute im 0 v = pure _ from rfl,
      map_pure,map_pure] at e
    exact congrArg Execution.state e
  subst v
  have := g.frame.2.1
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  simp only [ExecCost.add,Nat.zero_add]
  refine tr.linked code h.toBounds ?_ ⟨⟨le_rfl,by omega⟩,?_,?_⟩ (fun eq => (startPC eq).elim)
  · intro q ok high
    exact (TopBatch.read_congr mem _).trans (complete g s q ok (by omega))
  · intro q m
    cases m
  · intro k lt
    obtain ⟨pos,_,_⟩ := link_bounds (k := k) h.toBounds (by omega)
    refine .inl ⟨lt,(congrFun mem _).trans ?_⟩
    exact TopBatch.mem_other _ _ (n := g.f+44) ⟨by omega,by omega⟩ _ (by omega)
end
#print axioms Batch.linked
end Alias29.U2752.HT3.Loop
