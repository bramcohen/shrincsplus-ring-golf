import HT3LaunchCompare2752
import HT3Matched2752
import HT3LaunchVisits2752
import HT3LaunchParentFields2752
import TopSeekZero
import HT3LaunchBranchFields2752
import TopSeekDescend

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek (word word_eq_getWord32)
variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s v w : MachineState}

theorem PairKept.trans (a : PairKept s v) (b : PairKept v w) : PairKept s w :=
  ⟨fun r hr => (b.regs r hr).trans (a.regs r hr),
   fun p lo hi => (b.mem p lo hi).trans (a.mem p lo hi)⟩

theorem FirstPair.ready (pair : FirstPair m s w) (r : Loaded m h seed ra sp s)
    (safe : PairKept s w) :
    TopHash.PairReady w ∧ Matched.Table w 0 1 ∧ (TopHash.slot w).toNat + 32 ≤ 0x830000 := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := r.trace
  obtain ⟨a,t,heap,mem⟩ := record.snapshot.init
  have keep (p : Word) (lo : 0x94008 ≤ p.toNat) (hi : p.toNat < 0x96018) :
      w.getMem p = t.getMem p := by
    refine (safe.mem p lo hi).trans ((par.keep p ?_ ?_).trans (mem p (by omega) (by omega)))
    · rintro rfl; exact absurd hi (by decide)
    · rintro rfl; exact absurd hi (by decide)
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (lo : 0x94008 ≤ (addr i + alignToDword (BitVec.ofNat 64 off)).toNat)
      (hi : (addr i + alignToDword (BitVec.ofNat 64 off)).toNat < 0x96018) :
      word w (addr i) off = (t.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [← word_eq_getWord32 al,word,word,keep _ lo hi]
  have reg (x : Reg) (hx : x ∈ FirstEntry.persistent) : w.getReg x = u.getReg x :=
    (safe.regs x hx).trans (par.retained x hx)
  have port := record.snapshot.ports
  have input : TopHash.Ports w := ⟨(reg _ (by decide)).trans port.mode,
    (reg _ (by decide)).trans port.src,(reg _ (by decide)).trans port.bytes,
    (reg _ (by decide)).trans port.dst,(reg _ (by decide)).trans port.radix⟩
  have node : TopHash.Span (w.getReg .x4) 64 := by rw [pair.frame]; constructor <;> decide
  have ready : TopHash.PairReady w := by
    refine ⟨input,?_,node,?_,?_⟩
    · rw [pair.frame,reg .x6 (by decide),record.snapshot.root]; decide
    · rw [pair.left]; constructor <;> decide
    · rw [pair.right]; constructor <;> decide
  have data := heap.readback 256 (by decide) (by decide)
  have list : ((Frames.lists 256).truncate 32).zeroExtend 64 = 0x48f450 := by decide +kernel
  have start : TopHash.start w = 0x48f450 := by
    rw [TopHash.start,pair.frame]
    exact (rd 256 0 (by decide) (by decide) (by decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.start).trans list)
  have slot : TopHash.slot w = 0x48f450 := by
    rw [TopHash.slot,pair.frame]
    exact (rd 256 4 (by decide) (by decide) (by decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.finish).trans list)
  have parent : TopHash.parent w = addr 128 := by
    rw [TopHash.parent,pair.frame]
    exact (rd 256 20 (by decide) (by decide) (by decide)).trans
      (congrArg (BitVec.zeroExtend 64) data.parent)
  refine ⟨ready,⟨⟨node,?_,?_,?_,?_⟩,?_,?_,?_,by unfold Fits; decide,?_⟩,by rw [slot]; decide⟩
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [pair.frame,slot]; decide
  · rw [parent,slot]; decide
  · rw [pair.frame,start]; decide
  · rw [start]; decide
  · rw [start,slot]; rfl
  · rw [TopHash.modulus,parent]
    exact (rd 128 12 (by decide) (by decide) (by decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 128 (by decide) (by decide)).modulus)

theorem Loaded.first_table (r : Loaded m h seed ra sp s)
    (start : word s (addr 512) 0 = 0x4bbb50) :
    ∃ w k, Runs m h s w (105+k) (252+k) 1 ∧ k ≤ 14 ∧ FirstPair m s w ∧
      TopHash.PairReady w ∧ Matched.Table w 0 1 ∧ (TopHash.slot w).toNat + 32 ≤ 0x830000 := by
  obtain ⟨v,k,path,le,pc,d,a⟩ := r.right_draw_full
  obtain ⟨w,test,out,b⟩ := d.pair_full pc start
  exact ⟨w,k,LeafAll.price_eq (LeafAll.join path (LeafAll.steps test))
    (by omega) (by omega) rfl,le,out,out.ready r (a.trans b)⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopCombine (loc)
open TopHash (slot pairWords packet PairReady)
open LeafAll (caller)
variable {m : Mode} {s t u : MachineState} {p : Nat}

def parentAnswer (h : Hash) (s : MachineState) := h (packet (pairWords s))

theorem FirstPair.insert (r : FirstPair m s t) (ports : PairReady t)
    (space : Matched.Table t 0 p) (h : Hash) :
    ∃ u k, Runs m h t u (43+k) (190+k) 1 ∧ k ≤ 8 ∧
      u.pc = loc (caller m) 159 ∧
      Matched.Inserted (caller m) t u (parentAnswer h t) 0 p := by
  have code : Matched.Blocks m.image (caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have here : t.pc = loc (caller m) 206 + 136 := by
    rw [r.pc]; cases m <;> rfl
  have sim := ports.saved code.hash here space.space space.fit space.modEq
  obtain ⟨v,path,atScan,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨43,190,1,1⟩)
    (P := fun v a => v.pc = loc (caller m) 206 + 308 ∧
      TopHash.Saved t v a (t.getReg .x17) (t.getReg .x18) p)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have run : Runs m h t v 43 190 1 := path
  have fresh : Matched.Fresh t v (parentAnswer h t) 0 p := Matched.fresh space saved
  have pc : v.pc = loc (caller m) 283 := by
    rw [atScan]; cases m <;> rfl
  obtain ⟨u,k,steps,le,done⟩ := fresh.layout.run code.twins pc
  have out := Matched.insert space fresh done
  refine ⟨u,k,LeafAll.join run (LeafAll.steps steps),le,?_,out⟩
  rw [out.pc,r.mode,Matched.destination,if_pos rfl]

theorem FirstPair.marks {a : BitVec 256} (r : FirstPair m s t)
    (out : Matched.Inserted (caller m) t u a 0 p)
    (room : (slot t).toNat + 32 ≤ 0x830000) :
    ∀ q, Retained.Bank q → u.getMem q = t.getMem q := by
  obtain ⟨v,fresh,done⟩ := out.scan
  obtain ⟨z,scan,_,kept⟩ := done.scan
  obtain ⟨w,parsed,pos,entry⟩ := fresh.saved
  rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_⟩
  · intro q bank
    have high := bank.1
    have ne : q ≠ v.getReg .x4 := by
      rw [fresh.frame,r.frame]
      rintro rfl
      exact absurd high (by decide)
    rw [kept q ne,same,entry.mem _ (.inr (by rw [pos]; omega)),
      parsed.mem _ (.inr (by omega))]
  · omega

structure FirstInsertion (m : Mode) (h : Hash) (s u : MachineState) : Prop where
  pc : u.pc = loc (caller m) 159
  trace : ∃ t k l, Runs m h s t (105+k) (252+k) 1 ∧ k ≤ 14 ∧ FirstPair m s t ∧
    Runs m h t u (43+l) (190+l) 1 ∧ l ≤ 8 ∧
    Matched.Inserted (caller m) t u (parentAnswer h t) 0 1
  marks : ∀ q, Retained.Bank q → u.getMem q = s.getMem q

theorem Loaded.first_insert {h : Hash} {seed : BitVec 128} {ra sp : Word}
    (r : Loaded m h seed ra sp s) :
    ∃ u k, Runs m h s u (148+k) (442+k) 2 ∧ k ≤ 22 ∧ FirstInsertion m h s u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,parent⟩ := r.trace
  obtain ⟨t,i,front,hi,pair,ports,space,room⟩ := r.first_table parent.start
  obtain ⟨u,j,path,hj,pc,inserted⟩ := pair.insert ports space h
  refine ⟨u,i+j,LeafAll.price_eq (LeafAll.join front path) (by omega) (by omega) rfl,
    by omega,pc,⟨t,i,j,front,hi,pair,path,hj,inserted⟩,?_⟩
  intro q bank
  exact (pair.marks inserted room q bank).trans (pair.keep q (le_trans (by decide) bank.1))

theorem keygen_insert (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t u i j, Runs .keygen h s u i j 380726 ∧ i ≤ 29276647 ∧ j ≤ 87097117 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧ FirstInsertion .keygen h t u := by
  obtain ⟨t,i,j,front,hi,hj,loaded⟩ := keygen Signer.image Verifier.image sk h
  obtain ⟨u,k,path,le,out⟩ := loaded.first_insert
  exact ⟨t,u,_,_,LeafAll.join front path,by omega,by omega,loaded,out⟩

theorem signer_insert (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t u i j, Runs .sign h s u i j 380726 ∧ i ≤ 31226639 ∧ j ≤ 89048345 ∧
      First sk h t ∧ FirstInsertion .sign h t u ∧ Retained.Range h s u 0 389340 i := by
  obtain ⟨t,i,j,front,hi,hj,loaded,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨u,k,path,le,out⟩ := Loaded.first_insert loaded
  exact ⟨t,u,_,_,LeafAll.join front path,by omega,by omega,loaded,out,
    marks.trans (Retained.skip ⟨_,2,path⟩ marks.bound out.marks)⟩
end
section
open ShrincsGolf RiscvZkvm.Rv64
open Frames (addr)
open TopSeek
variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s t u v : MachineState}

structure InsertFrame (s u : MachineState) : Prop where
  frame : u.getReg .x4 = addr 256
  mode : u.getReg .x7 = 0
  parent : field u 20 = addr 128
  start : word u (addr 256) 0 = 0x48f450
  keep : ∀ q : Word, 0x94000 ≤ q.toNat → q.toNat < 0x96080 →
    q ≠ addr 256 → q ≠ addr 256 + 24 → u.getMem q = s.getMem q
  regs : ∀ r ∈ FirstEntry.persistent, u.getReg r = s.getReg r

structure InsertKeep (s u : MachineState) : Prop where
  stack : u.getReg .x2 = s.getReg .x2
  tree : u.getMem 0x2008 = s.getMem 0x2008
  mem : ∀ q : Word, 0x80000 ≤ q.toNat → q.toNat < 0xb2010 →
    q ≠ addr 513 → q ≠ addr 256 → q ≠ addr 256 + 24 → u.getMem q = s.getMem q

structure SavedDraw (u : MachineState) : Prop where
  step : word u (addr 256) 24 = 1
  cursor : word u (addr 256) 28 = 0x4bbb70
  right : word u (addr 513) 0 = 0x4bbcb8

theorem SavedDraw.move (d : SavedDraw u)
    (keep : ∀ q ∈ [addr 256+24,addr 513], v.getMem q = u.getMem q) : SavedDraw v := by
  refine ⟨?_,?_,?_⟩
  · change (extractWord32 (v.getMem (addr 256+24)) 0).zeroExtend 64 = _
    rw [keep _ (by decide)]; exact d.step
  · change (extractWord32 (v.getMem (addr 256+24)) 1).zeroExtend 64 = _
    rw [keep _ (by decide)]; exact d.cursor
  · rw [← first_eq,first,keep _ (by decide)]; exact d.right

private theorem pair_frame (d : RightDraw s v) (pc : v.pc = loc (seek m) 24)
    (start : word s (addr 512) 0 = 0x4bbb50) (prior : BeforeInsert s v) :
    ∃ w, Steps m.image v 19 19 w ∧ FirstPair m s w ∧ BeforeInsert s w ∧
      word w (addr 513) 0 = 0x4bbcb8 ∧ label w 0x4bbcb8 = 0 := by
  obtain ⟨w,st,fp,x2,regs,mem,stepEq⟩ := d.pair_step pc start
  exact ⟨w,st,fp,⟨x2.trans prior.stack,(mem _ (by decide)).trans prior.tree,
    fun r hr => (regs r hr).trans (prior.regs r hr),
    fun q lo hi right ne => (mem q ne).trans (prior.mem q lo hi right ne),
    stepEq.trans prior.step⟩,
    by rw [word,mem _ (by decide)]; exact d.start,
    by rw [label,word,mem _ (by decide)]; exact d.right⟩

private theorem installed (r : Loaded m h seed ra sp s) :
    word s (addr 256) 0 = 0x48f450 ∧ word s (addr 256) 20 = addr 128 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,record,parent⟩ := r.trace
  obtain ⟨a,v,heap,mem⟩ := record.snapshot.init
  have rd (off : Nat) (lo : 0x96000 ≤ (addr 256 + alignToDword (BitVec.ofNat 64 off)).toNat)
      (hi : (addr 256 + alignToDword (BitVec.ofNat 64 off)).toNat < 0x96018) :
      word s (addr 256) off = (v.getWord32 (addr 256 + BitVec.ofNat 64 off)).zeroExtend 64 := by
    have same (p : Word) (low : 0x96000 ≤ p.toNat) (high : p.toNat < 0x96018) :
        s.getMem p = v.getMem p := by
      refine (parent.keep p ?_ ?_).trans (mem p (by omega) (by omega)) <;>
        rintro rfl <;> exact absurd high (by decide)
    rw [← word_eq_getWord32 (p := addr 256) (by decide),word,word,same _ lo hi]
  have data := heap.readback 256 (by decide) (by decide)
  have list : ((Frames.lists 256).truncate 32).zeroExtend 64 = 0x48f450 := by decide +kernel
  exact ⟨(rd 0 (by decide) (by decide)).trans ((congrArg (BitVec.zeroExtend 64) data.start).trans list),
    (rd 20 (by decide) (by decide)).trans (congrArg (BitVec.zeroExtend 64) data.parent)⟩

private theorem after_insert (r : Loaded m h seed ra sp s) (pair : FirstPair m s t)
    (prior : BeforeInsert s t) (draw : SavedDraw t) (table : Matched.Table t 0 1)
    (out : Matched.Inserted (LeafAll.caller m) t u (parentAnswer h t) 0 1) :
    InsertFrame s u ∧ InsertKeep s u ∧ SavedDraw u ∧ label u 0x4bbcb8 = label t 0x4bbcb8 := by
  obtain ⟨initial,parent⟩ := installed r
  have start : TopHash.start t = 0x48f450 := by
    rw [TopHash.start,pair.frame,prior.mem _ (by decide) (by decide) (by decide) (by decide)]
    exact initial
  have pos := table.count; rw [start] at pos
  have slotEq : (TopHash.slot t).toNat = 0x48f450 := pos.symm
  have frame := (out.regs .x4 (by decide)).trans pair.frame
  have safe (p : Word) (hi : p.toNat < 0xb2010) (ne : p ≠ addr 256)
      (tree : p = 0x2008 ∨ 0x80000 ≤ p.toNat) : u.getMem p = t.getMem p := by
    obtain ⟨v,fresh,done⟩ := out.scan
    obtain ⟨z,scan,_,kept⟩ := done.scan
    obtain ⟨w,parsed,slot,entry⟩ := fresh.saved
    rcases scan with ⟨_,_,same⟩ | ⟨i,bad,_⟩
    · rw [kept p (by rw [fresh.frame,pair.frame]; exact ne),same,
        entry.mem _ (.inl (by rw [slot,slotEq]; omega))]
      rcases tree with rfl | lo; · exact parsed.tree; · exact parsed.mem _ (.inr (by omega))
    · omega
  have all : InsertKeep s u := ⟨(out.regs _ (by decide)).trans prior.stack,
    (safe _ (by decide) (by decide) (.inl rfl)).trans prior.tree,
    fun p lo hi right ne cur =>
      (safe p hi ne (.inr lo)).trans (prior.mem p lo hi right cur)⟩
  have keep (p : Word) (lo : 0x94000 ≤ p.toNat) (hi : p.toNat < 0x96080)
      (ne : p ≠ addr 256) (cur : p ≠ addr 256 + 24) : u.getMem p = s.getMem p :=
    all.mem p (by omega) (by omega) (by rintro rfl; exact absurd hi (by decide)) ne cur
  refine ⟨⟨frame,(out.regs _ (by decide)).trans pair.mode,
    by rw [field,frame,word,keep _ (by decide) (by decide) (by decide) (by decide)]; exact parent,
    by have st := out.startEq.trans start; rwa [TopHash.start,frame] at st,keep,?_⟩,
    all,draw.move ?_,?_⟩
  · intro reg hr
    refine Eq.trans ?_ (prior.regs reg hr)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact out.regs _ (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> exact safe _ (by decide) (by decide) (.inr (by decide))
  · obtain ⟨v,fresh,done⟩ := out.scan
    obtain ⟨_,scan,_,kept⟩ := done.scan
    obtain ⟨_,parsed,slot,entry⟩ := fresh.saved
    rcases scan with ⟨_,_,same⟩ | ⟨i,bad,_⟩
    · change (extractWord32 (u.getMem 0x4bbcd0) 0).zeroExtend 64 = _
      rw [kept _ (by rw [fresh.frame,pair.frame]; decide),same,
        entry.mem _ (.inr (by rw [slot,slotEq]; decide)),parsed.mem _ (by decide)]
    · omega

theorem Loaded.first_insert_label (r : Loaded m h seed ra sp s) :
    ∃ u k, Runs m h s u (148+k) (442+k) 2 ∧ k ≤ 22 ∧
      FirstInsertion m h s u ∧ InsertFrame s u ∧ InsertKeep s u ∧ SavedDraw u ∧
      label u 0x4bbcb8 = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,parent⟩ := r.trace
  obtain ⟨v,i,path,hi,pc,d,a⟩ := r.draw_frame
  obtain ⟨t,steps,pair,b,right,zero⟩ := pair_frame d pc parent.start a
  have front : Runs m h s t (105+i) (252+i) 1 :=
    LeafAll.price_eq (LeafAll.join path (LeafAll.steps steps)) (by omega) (by omega) rfl
  obtain ⟨ports,space,room⟩ := pair.ready r b.pair
  obtain ⟨u,j,tail,hj,here,inserted⟩ := pair.insert ports space h
  obtain ⟨f,keep,saved,eq⟩ := after_insert r pair b ⟨b.step,pair.cursor,right⟩ space inserted
  refine ⟨u,i+j,LeafAll.price_eq (LeafAll.join front tail) (by omega) (by omega) rfl,
    by omega,⟨here,⟨t,i,j,front,hi,pair,tail,hj,inserted⟩,?_⟩,
    f,keep,saved,eq.trans zero⟩
  intro q bank
  exact (pair.marks inserted room q bank).trans (pair.keep q (le_trans (by decide) bank.1))

theorem Loaded.first_insert_saved (r : Loaded m h seed ra sp s) :
    ∃ u k, Runs m h s u (148+k) (442+k) 2 ∧ k ≤ 22 ∧
      FirstInsertion m h s u ∧ InsertFrame s u ∧ InsertKeep s u ∧ SavedDraw u := by
  obtain ⟨u,k,path,hk,i,f,b,d,_⟩ := r.first_insert_label
  exact ⟨u,k,path,hk,i,f,b,d⟩

theorem Loaded.first_insert_keep (r : Loaded m h seed ra sp s) :
    ∃ u k, Runs m h s u (148+k) (442+k) 2 ∧ k ≤ 22 ∧
      FirstInsertion m h s u ∧ InsertFrame s u ∧ InsertKeep s u := by
  obtain ⟨u,k,path,hk,i,f,b,_⟩ := r.first_insert_saved
  exact ⟨u,k,path,hk,i,f,b⟩

theorem Loaded.first_insert_frame (r : Loaded m h seed ra sp s) :
    ∃ u k, Runs m h s u (148+k) (442+k) 2 ∧ k ≤ 22 ∧
      FirstInsertion m h s u ∧ InsertFrame s u := by
  obtain ⟨u,k,path,hk,r,f,_⟩ := r.first_insert_keep
  exact ⟨u,k,path,hk,r,f⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Frames (addr)
open TopSeek
variable {m : Mode} {h : Hash} {s u v : MachineState}
  {seed : BitVec 128} {ra sp : Word}

structure FirstAscent (m : Mode) (h : Hash) (s v : MachineState) : Prop where
  pc : v.pc = seek m
  frame : v.getReg .x4 = addr 128
  step : word v (addr 128) 24 = 1
  cursor : word v (addr 128) 28 = 0
  sibling : word v (addr 257) 0 = 0x48f7f8
  trace : ∃ u, FirstInsertion m h s u ∧ InsertFrame s u ∧
    Steps m.image u 21 21 v ∧ AfterZero (addr 128) u v
  marks : ∀ q, Retained.Bank q → v.getMem q = s.getMem q

theorem FirstInsertion.up_frame (r : FirstInsertion m h s u) (frame : InsertFrame s u)
    (fields : ParentFields s) :
    ∃ v, Steps m.image u 21 21 v ∧ FirstAscent m h s v ∧ AfterZero (addr 128) u v := by
  have c : Shared m.image (seek m) := by
    left
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have here : u.pc = loc (seek m) 18 := by rw [r.pc]; cases m <;> rfl
  have f := fields.move frame.keep
  obtain ⟨v,path,pc,out⟩ := c.zero_draw here frame.mode frame.parent f.step
    (by rw [frame.frame]; unfold Span; decide) (by unfold Span; decide)
    (by rw [frame.frame]; unfold Span; decide)
    (by rw [frame.frame,frame.start]; unfold Span; decide)
  refine ⟨v,path,⟨pc,out.frame,out.step,out.cursor,?_,⟨u,r,frame,path,out⟩,?_⟩,out⟩
  · rw [word,out.keep _ (by decide)]
    exact f.start
  · intro q bank
    exact (out.keep q (by rintro rfl; exact absurd bank.1 (by decide))).trans (r.marks q bank)

theorem FirstInsertion.up (r : FirstInsertion m h s u) (frame : InsertFrame s u)
    (fields : ParentFields s) :
    ∃ v, Steps m.image u 21 21 v ∧ FirstAscent m h s v := by
  obtain ⟨v,path,out,_⟩ := r.up_frame frame fields
  exact ⟨v,path,out⟩

theorem Loaded.first_ascent (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (169+k) (463+k) 2 ∧ k ≤ 22 ∧ FirstAscent m h s v := by
  obtain ⟨u,k,path,hk,insert,frame⟩ := r.first_insert_frame
  obtain ⟨v,up,out⟩ := insert.up frame r.parent_fields
  exact ⟨v,k,LeafAll.price_eq (LeafAll.join path (LeafAll.steps up))
    (by omega) (by omega) rfl,hk,out⟩

theorem keygen_ascent (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t v i j, Runs .keygen h s v i j 380726 ∧ i ≤ 29276668 ∧ j ≤ 87097138 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧ FirstAscent .keygen h t v := by
  obtain ⟨t,i,j,front,hi,hj,loaded⟩ := keygen Signer.image Verifier.image sk h
  obtain ⟨v,k,path,le,out⟩ := loaded.first_ascent
  exact ⟨t,v,_,_,LeafAll.join front path,by omega,by omega,loaded,out⟩

theorem signer_ascent (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t v i j, Runs .sign h s v i j 380726 ∧ i ≤ 31226660 ∧ j ≤ 89048366 ∧
      First sk h t ∧ FirstAscent .sign h t v ∧ Retained.Range h s v 0 389340 i := by
  obtain ⟨t,i,j,front,hi,hj,loaded,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨v,k,path,le,out⟩ := Loaded.first_ascent loaded
  exact ⟨t,v,_,_,LeafAll.join front path,by omega,by omega,loaded,out,
    marks.trans (Retained.skip ⟨_,2,path⟩ marks.bound out.marks)⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Frames (addr)
open TopSeek
variable {m : Mode} {h : Hash} {s u v : MachineState}
  {seed : BitVec 128} {ra sp : Word}

theorem FirstAscent.branch_fields (a : FirstAscent m h s u) (f : BranchFields s) :
    BranchFields u := by
  obtain ⟨_,_,insert,_,out⟩ := a.trace
  refine f.move (fun q lo hi n a b =>
    (out.keep q n).trans (insert.keep q lo hi a b)) ?_ (out.mode.trans f.mode.symm)
  exact (out.regs _ (by decide)).trans (insert.regs _ (by decide))

structure NextTip (m : Mode) (h : Hash) (s v : MachineState) : Prop where
  pc : v.pc = seek m
  frame : v.getReg .x4 = addr 514
  mode : v.getReg .x7 = 0
  ref : v.getReg .x6 = 0x92040
  path : ∃ u, FirstAscent m h s u ∧ Steps m.image u 36 36 v ∧ Kept u v
  marks : ∀ q, Retained.Bank q → v.getMem q = s.getMem q

theorem FirstAscent.next_tip_frame (a : FirstAscent m h s u) (f : BranchFields s) :
    ∃ v, Steps m.image u 36 36 v ∧ NextTip m h s v ∧ Kept u v := by
  have c : CodeAt m.image (seek m) code := mode_seek m
  have r := a.branch_fields f
  obtain ⟨t,down,pc,child,kept⟩ :=
    descend_child c a.pc a.frame (by rw [r.ref]; decide) r.mode
      (by unfold Span; decide) r.room128 r.left128 (by decide) a.step a.cursor
  have frame : t.getReg .x4 = addr 257 := child
  have n : BranchFields t := r.move (fun q _ _ _ _ _ => congrFun kept.mem q)
    (kept.regs _ (by decide)) (kept.regs _ (by decide))
  obtain ⟨v,desc,dest,leaf,last⟩ :=
    descend_child c pc frame (by rw [n.ref]; decide) n.mode
      (by unfold Span; decide) n.room257 n.left257 (by decide) n.step257 n.cursor257
  have same := kept.trans last
  exact ⟨v,down.trans desc,⟨dest,leaf,(last.regs _ (by decide)).trans n.mode,
    (last.regs _ (by decide)).trans n.ref,⟨u,a,down.trans desc,same⟩,
    fun q bank => (congrFun same.mem q).trans (a.marks q bank)⟩,same⟩

theorem FirstAscent.next_tip (a : FirstAscent m h s u) (f : BranchFields s) :
    ∃ v, Steps m.image u 36 36 v ∧ NextTip m h s v := by
  obtain ⟨v,path,out,_⟩ := a.next_tip_frame f
  exact ⟨v,path,out⟩

theorem Loaded.next_tip (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (205+k) (499+k) 2 ∧ k ≤ 22 ∧ NextTip m h s v := by
  obtain ⟨u,k,path,hk,up⟩ := r.first_ascent
  obtain ⟨v,down,out⟩ := up.next_tip r.branch_fields
  exact ⟨v,k,LeafAll.price_eq (LeafAll.join path (LeafAll.steps down))
    (by omega) (by omega) rfl,hk,out⟩

theorem keygen_next_tip (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t v i j, Runs .keygen h s v i j 380726 ∧ i ≤ 29276704 ∧ j ≤ 87097174 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧ NextTip .keygen h t v := by
  obtain ⟨t,i,j,front,hi,hj,loaded⟩ := keygen Signer.image Verifier.image sk h
  obtain ⟨v,k,path,le,out⟩ := loaded.next_tip
  exact ⟨t,v,_,_,LeafAll.join front path,by omega,by omega,loaded,out⟩

theorem signer_next_tip (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t v i j, Runs .sign h s v i j 380726 ∧ i ≤ 31226696 ∧ j ≤ 89048402 ∧
      First sk h t ∧ NextTip .sign h t v ∧ Retained.Range h s v 0 389340 i := by
  obtain ⟨t,i,j,front,hi,hj,loaded,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨v,k,path,le,out⟩ := Loaded.next_tip loaded
  exact ⟨t,v,_,_,LeafAll.join front path,by omega,by omega,loaded,out,
    marks.trans (Retained.skip ⟨_,2,path⟩ marks.bound out.marks)⟩
end
#print axioms FirstAscent.next_tip_frame
#print axioms FirstAscent.next_tip
#print axioms Loaded.next_tip
#print axioms keygen_next_tip
#print axioms signer_next_tip
end Alias29.U2752.HT3.Launch
