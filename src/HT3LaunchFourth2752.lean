import HT3LaunchDown2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Uniform2752.JoinLabel (divisor)
open TopSeek
variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {seed : BitVec 128} {ra sp : Word}

def thirdSafe (q : Word) : Prop :=
  0x80000 ≤ q.toNat ∧ q.toNat < 0xb2010 ∧
  q ≠ addr 513 ∧ q ≠ addr 256 ∧ q ≠ addr 256 + 24 ∧ q ≠ addr 128 + 24

structure ThirdSeek (m : Mode) (h : Hash) (s v : MachineState) : Prop
    extends NextTip m h s v where
  stack : v.getReg .x2 = s.getReg .x2
  tree : v.getMem 0x2008 = s.getMem 0x2008
  keep : ∀ q, thirdSafe q → v.getMem q = s.getMem q
  regs : ∀ r ∈ FirstEntry.persistent, v.getReg r = s.getReg r

theorem Loaded.third_seek_label (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (205+k) (499+k) 2 ∧ k ≤ 22 ∧ SavedDraw v ∧
      label v 0x4bbcb8 = 0 ∧ ThirdSeek m h s v := by
  obtain ⟨t,k,path,hk,insert,frame,before,saved,zero⟩ := r.first_insert_label
  obtain ⟨u,up,asc,after⟩ := insert.up_frame frame r.parent_fields
  obtain ⟨v,down,tip,kept⟩ := asc.next_tip_frame r.branch_fields
  refine ⟨v,k,LeafAll.price_eq (LeafAll.join path (LeafAll.steps (up.trans down)))
    (by omega) (by omega) rfl,hk,saved.move ?_,?_,tip,
    (kept.regs _ (by decide)).trans ((after.regs _ (by decide)).trans before.stack),
    (congrFun kept.mem _).trans ((after.keep _ (by decide)).trans before.tree),?_,?_⟩
  · intro p hp
    refine (congrFun kept.mem p).trans (after.keep p ?_)
    rintro rfl
    exact absurd hp (by decide)
  · rw [label,word,MachineState.getMem,kept.mem]
    change (extractWord32 (u.getMem 0x4bbcd0) 0).zeroExtend 64 = _
    rw [after.keep _ (by decide)]; exact zero
  · rintro p ⟨lo,hi,a,b,c,d⟩
    exact (congrFun kept.mem p).trans ((after.keep p d).trans (before.mem p lo hi a b c))
  · intro reg hr
    refine Eq.trans ?_ (frame.regs reg hr)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (kept.regs _ (by decide)).trans (after.regs _ (by decide))

theorem Loaded.third_seek_saved (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (205+k) (499+k) 2 ∧ k ≤ 22 ∧ SavedDraw v ∧ ThirdSeek m h s v := by
  obtain ⟨v,k,path,hk,d,_,tip⟩ := r.third_seek_label
  exact ⟨v,k,path,hk,d,tip⟩

theorem Loaded.third_seek (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (205+k) (499+k) 2 ∧ k ≤ 22 ∧ ThirdSeek m h s v := by
  obtain ⟨v,k,path,hk,_,tip⟩ := r.third_seek_saved
  exact ⟨v,k,path,hk,tip⟩

def installedWord (p : Word) : Prop :=
  0x92040 ≤ p.toNat ∧ p.toNat < 0x9ee00 ∧ p ≠ addr 512 ∧ thirdSafe p

theorem ThirdSeek.installed (a : ThirdSeek m h s v) (r : Loaded m h seed ra sp s) :
    TopHash.Ports v ∧ ∃ x y, Frames.Heap 823 x y ∧
      ∀ p, installedWord p → v.getMem p = y.getMem p := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := r.trace
  obtain ⟨x,y,heap,mem⟩ := record.snapshot.init
  have reg (i : Reg) (hi : i ∈ FirstEntry.persistent) : v.getReg i = u.getReg i :=
    (a.regs i hi).trans (par.retained i hi)
  have port := record.snapshot.ports
  refine ⟨⟨(reg _ (by decide)).trans port.mode,(reg _ (by decide)).trans port.src,
    (reg _ (by decide)).trans port.bytes,(reg _ (by decide)).trans port.dst,
    (reg _ (by decide)).trans port.radix⟩,x,y,heap,?_⟩
  rintro p ⟨lo,hi,left,safe⟩
  exact (a.keep p safe).trans ((par.keep p left safe.2.2.2.2.1).trans (mem p lo hi))

structure ThirdTip (m : Mode) (v t : MachineState) : Prop where
  pc : t.pc = rightPC m
  frame : t.getReg .x4 = addr 514
  triple : TopHash.triple t = 0x80090
  header : TopHash.header t = 0x23100
  nonce : TopHash.nonce t = 0
  parent : TopHash.parent t = addr 257
  start : TopHash.start t = 0x4bbe20
  slot : TopHash.slot t = 0x4bbe20
  modulus : TopHash.modulus t = divisor 1
  ready : TopHash.TipReady t
  space : TopHash.Space t
  kept : Kept v t

theorem ThirdSeek.tip (a : ThirdSeek m h s v) (r : Loaded m h seed ra sp s) :
    ∃ t, Steps m.image v 6 6 t ∧ ThirdTip m v t := by
  obtain ⟨ports,x,y,heap,keep⟩ := a.installed r
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (safe : installedWord (addr i + alignToDword (BitVec.ofNat 64 off))) :
      word v (addr i) off = (y.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [← word_eq_getWord32 al,word,word,keep _ safe]
  have leaf := heap.readback 514 (by decide) (by decide)
  have par := heap.readback 257 (by decide) (by decide)
  have get (i : Nat) := rd 514 i (by decide)
  have left : word v (addr 514) 16 = 0 :=
    (get 16 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) leaf.left)
  have room : (word v (addr 514) 4).ult (word v (addr 514) 8) = true := by
    rw [get 4 (by unfold installedWord thirdSafe; decide),
      get 8 (by unfold installedWord thirdSafe; decide)]
    rw (config := { transparency := .default }) [leaf.finish,leaf.limit]
    decide +kernel
  have code : CodeAt m.image (seek m) TopSeek.code := mode_seek m
  have hf : root v = false := by rw [root,a.frame,a.ref]; decide
  have free : TopSeek.full v = false := by
    rw [TopSeek.full,field,field,a.frame,room]
    rfl
  obtain ⟨t,run,pc,pos,k⟩ := TopSeek.seek code a.pc (by rw [a.frame]; unfold Span; decide)
  simp only [seekPC,seekCost,hf,free,Bool.false_eq_true,if_false] at run pc
  rw [TopSeek.tip,field,a.frame,left] at pc
  have ptr := pos.trans a.frame
  have same (p : Word) : t.getMem p = v.getMem p := congrFun k.mem p
  have list : ((Frames.lists 514).truncate 32).zeroExtend 64 = 0x4bbe20 := by decide +kernel
  have triple : TopHash.triple t = 0x80090 := by
    rw [TopHash.triple,ptr,same]
    exact (get 40 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (leaf.triple (by decide)))
  have parent : TopHash.parent t = addr 257 := by
    rw [TopHash.parent,ptr,same]
    exact (get 20 (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) leaf.parent)
  have slot : TopHash.slot t = 0x4bbe20 := by
    rw [TopHash.slot,ptr,same]
    exact (get 4 (by unfold installedWord thirdSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) leaf.finish).trans list)
  have start : TopHash.start t = 0x4bbe20 := by
    rw [TopHash.start,ptr,same]
    exact (get 0 (by unfold installedWord thirdSafe; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) leaf.start).trans list)
  have node : TopHash.Span (t.getReg .x4) 64 := by rw [ptr]; constructor <;> decide
  have ready : TopHash.TipReady t := by
    refine ⟨⟨(k.regs _ (by decide)).trans ports.mode,(k.regs _ (by decide)).trans ports.src,
      (k.regs _ (by decide)).trans ports.bytes,(k.regs _ (by decide)).trans ports.dst,
      (k.regs _ (by decide)).trans ports.radix⟩,node,?_⟩
    rw [triple]; constructor <;> decide
  refine ⟨t,run,pc.trans (by cases m <;> rfl),ptr,triple,?_,?_,parent,start,slot,?_,ready,
    ⟨node,?_,?_,?_,?_⟩,k⟩
  · rw [TopHash.header,ptr,same,keep _ (by unfold installedWord thirdSafe; decide)]
    exact leaf.header
  · change (TopHash.slot t - TopHash.start t) >>> (5 : Nat) = 0
    rw [slot,start,BitVec.sub_self]
    rfl
  · rw [TopHash.modulus,parent,same]
    exact (rd 257 12 (by decide) (by unfold installedWord thirdSafe; decide)).trans
      (congrArg (BitVec.zeroExtend 64) par.modulus)
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [ptr,slot]; decide
  · rw [parent,slot]; decide
end
section
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.JoinLabel (Fits)
variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {seed : BitVec 128} {ra sp : Word}

def thirdWords (s : MachineState) : Nat → Word
  | 0 => 0x23100 ||| (s.getMem 0x800a0 <<< (40 : Nat)) |||
      (s.getMem 0x800b8 <<< (41 : Nat)) ||| (s.getMem 0x800d0 <<< (42 : Nat))
  | 1 => s.getMem 0x2008
  | 2 => s.getMem 0x80090
  | 3 => s.getMem 0x80098
  | 4 => s.getMem 0x800a8
  | 5 => s.getMem 0x800b0
  | 6 => s.getMem 0x800c0
  | 7 => s.getMem 0x800c8
  | _ => 0

def thirdAnswer (h : Hash) (s : MachineState) := h (TopHash.packet (thirdWords s))

theorem ThirdTip.words (tip : ThirdTip m v t) (a : ThirdSeek m h s v) :
    TopHash.tipWords t = thirdWords s := by
  have mem (p : Word) (safe : thirdSafe p) : t.getMem p = s.getMem p :=
    (congrFun tip.kept.mem p).trans (a.keep p safe)
  funext i
  match i with
  | 0 =>
    rw [TopHash.tipWords,TopHash.tipHeader,tip.header,tip.nonce,tip.triple,
      mem _ (by unfold thirdSafe; decide),mem _ (by unfold thirdSafe; decide),
      mem _ (by unfold thirdSafe; decide)]
    rfl
  | 1 => exact (congrFun tip.kept.mem _).trans a.tree
  | 2 | 3 | 4 | 5 | 6 | 7 =>
    rw [TopHash.tipWords,tip.triple,mem _ (by unfold thirdSafe; decide)]
    rfl
  | _+8 => rfl

structure ThirdRecord (u : MachineState) (a : BitVec 256) : Prop where
  value : (u.getMem 0x4bbe20).toNat + 2^64 * (u.getMem 0x4bbe28).toNat =
    a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120
  left : extractWord32 (u.getMem 0x4bbe30) 0 = 0
  right : extractWord32 (u.getMem 0x4bbe30) 1 = 0
  label : (extractWord32 (u.getMem 0x4bbe38) 0).toNat = 0
  twin : extractWord32 (u.getMem 0x4bbe38) 1 = 0

structure ThirdEntry (m : Mode) (h : Hash) (s v u : MachineState) : Prop where
  pc : u.pc = seek m + 0x238
  frame : u.getReg .x4 = addr 514
  slot : u.getReg .x8 = 0x4bbe20
  cursor : u.getReg .x16 = 0x4bbe20
  record : ThirdRecord u (thirdAnswer h s)
  regs : ∀ i ∈ Reg.x2 :: Reg.x7 :: FirstEntry.persistent, u.getReg i = v.getReg i
  tree : u.getMem 0x2008 = v.getMem 0x2008
  keep : ∀ p : Word, (p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) →
    (p.toNat < 0x4bbe20 ∨ 0x4bbe40 ≤ p.toNat) → u.getMem p = v.getMem p
  trace : ∃ t, Steps m.image v 6 6 t ∧ ThirdTip m v t ∧ Runs m h t u 62 209 1 ∧
    TopHash.Saved t u (thirdAnswer h s) 0 0 1

theorem ThirdSeek.entry (a : ThirdSeek m h s v) (r : Loaded m h seed ra sp s) :
    ∃ u, Runs m h v u 68 215 1 ∧ ThirdEntry m h s v u := by
  obtain ⟨t,steps,tip⟩ := a.tip r
  have code : CodeAt m.image (rightPC m) TopHash.code := by
    cases m with
    | keygen => exact TopHash.keygen
    | sign => exact TopHash.signerLegacy
  have sim := tip.ready.saved code tip.pc tip.space (m := 1) (by unfold Fits; decide) tip.modulus
  rw [tip.words a,tip.nonce] at sim
  obtain ⟨u,path,here,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨62,209,1,1⟩)
    (P := fun u a => u.pc = rightPC m + 308 ∧ TopHash.Saved t u a 0 0 1)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have run : Runs m h t u 62 209 1 := path
  obtain ⟨w,out,slot,e⟩ := saved
  have pos := slot.trans tip.slot
  have start : TopHash.start w = 0x4bbe20 := by
    rw [TopHash.start,out.regs _ (by decide),tip.frame,out.mem _ (.inr (by decide))]
    have old := tip.start
    rw [TopHash.start,tip.frame] at old
    exact old
  have val := e.value
  have lab := e.label
  have twin := e.twin
  have left := e.left
  have right := e.right
  rw [pos] at val lab twin left right
  rw [Nat.mod_one] at lab
  refine ⟨u,LeafAll.join (LeafAll.steps steps) run,here.trans (by cases m <;> rfl),
    (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans tip.frame),
    e.out.trans pos,e.scan.trans start,⟨val,left,right,lab,twin⟩,?_,?_,?_,
    t,steps,tip,run,w,out,slot,e⟩
  · intro reg hr
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans (tip.kept.regs _ (by decide)))
  · exact (e.mem _ (.inl (by rw [pos]; decide))).trans
      (out.tree.trans (congrFun tip.kept.mem _))
  · intro p away far
    exact (e.mem p (by rw [pos]; exact far)).trans
      ((out.mem p away).trans (congrFun tip.kept.mem p))
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TopSeek
variable {m : Mode} {h : Hash} {s t u v w y : MachineState}
  {seed : BitVec 128} {ra sp : Word}

structure ThirdReturn (m : Mode) (u w : MachineState) (k : Nat) : Prop where
  pc : w.pc = seek m
  frame : w.getReg .x4 = addr 257
  mode : w.getReg .x7 = 0
  step : word w (addr 257) 24 = 1
  cursor : word w (addr 257) 28 = 0
  start : word w (addr 514) 0 = 0x4bbe20
  finish : (extractWord32 (w.getMem (addr 514)) 1).toNat = 0x4bbe40
  keep : ∀ p, p ≠ addr 514 → p ≠ addr 257 + 24 → w.getMem p = u.getMem p
  regs : RegsPreserved ([.x16,.x19,.x26] ++ scratch) u w
  trace : ∃ x, Steps m.image u k k x ∧ TopTwins.Exit u x 0 (seek m + 0x238) ∧
    Steps m.image x 21 21 w ∧ AfterZero (addr 257) x w

theorem ThirdEntry.up (e : ThirdEntry m h s v u) (a : ThirdSeek m h s v)
    (r : Loaded m h seed ra sp s) :
    ∃ w k, Steps m.image u (k+21) (k+21) w ∧ k ≤ 8 ∧ ThirdReturn m u w k := by
  have twins : CodeAt m.image (seek m + 0x238) TopTwins.code := mode_twins m
  have code : Shared m.image (seek m) := by
    left
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have mode := (e.regs .x7 (by decide)).trans a.mode
  have ready : TopTwins.Layout u 0 := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [e.cursor,e.slot,e.frame] <;> decide
  obtain ⟨x,k,run,cost,out⟩ := ready.run twins e.pc
  have here : x.pc = loc (seek m) 18 := by
    rw [out.pc,TopTwins.target,mode,if_pos rfl]
    cases m <;> rfl
  have node := (out.regs .x4 (by decide)).trans e.frame
  obtain ⟨z,scan,_,rest⟩ := out.scan
  have keep (p : Word) (ne : p ≠ addr 514) : x.getMem p = u.getMem p := by
    rw [rest p (by rw [e.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_⟩
    · exact same p
    · omega
  obtain ⟨t,_,tip,_⟩ := e.trace
  have parent : field x 20 = addr 257 := by
    rw [field,node,word,keep _ (by decide),e.keep _ (by decide) (by decide)]
    have q := tip.parent
    rw [TopHash.parent,tip.frame,MachineState.getMem,tip.kept.mem] at q
    exact q
  have step : word x (addr 257) 24 = 0 := by
    rw [word,keep _ (by decide),e.keep _ (by decide) (by decide),
      a.keep _ (by unfold thirdSafe; decide)]
    exact r.branch_fields.step257
  have old := out.start
  rw [e.frame] at old
  have start : word x (addr 514) 0 = 0x4bbe20 := by
    rw [← first_eq,first,old,e.keep _ (by decide) (by decide)]
    have q := tip.start
    rw [TopHash.start,tip.frame,MachineState.getMem,tip.kept.mem] at q
    exact q
  obtain ⟨w,up,pc,back⟩ := code.zero_draw here ((out.regs _ (by decide)).trans mode)
    parent step (by rw [node]; unfold Span; decide) (by unfold Span; decide)
    (by rw [node]; unfold Span; decide) (by rw [node,start]; unfold Span; decide)
  refine ⟨w,k,run.trans up,cost,pc,back.frame,back.mode,back.step,back.cursor,?_,?_,
    fun p b c => (back.keep p c).trans (keep p b),
    out.regs.trans back.regs (by decide) (by decide),x,run,out,up,back⟩
  · rw [word,back.keep _ (by decide)]
    exact start
  · have last := out.newEnd
    rw [e.frame,e.slot] at last
    rw [back.keep _ (by decide)]
    exact last

structure FourthSeek (m : Mode) (h : Hash) (s y : MachineState) (k : Nat) : Prop where
  pc : y.pc = seek m
  frame : y.getReg .x4 = addr 515
  mode : y.getReg .x7 = 0
  step : word y (addr 257) 24 = 1
  cursor : word y (addr 257) 28 = 0
  start : word y (addr 514) 0 = 0x4bbe20
  finish : (extractWord32 (y.getMem (addr 514)) 1).toNat = 0x4bbe40
  record : ThirdRecord y (thirdAnswer h s)
  stack : y.getReg .x2 = s.getReg .x2
  tree : y.getMem 0x2008 = s.getMem 0x2008
  regs : ∀ i ∈ FirstEntry.persistent, y.getReg i = s.getReg i
  keep : ∀ p, thirdSafe p → p ≠ addr 514 → p ≠ addr 257 + 24 → y.getMem p = s.getMem p
  marks : ∀ p, Retained.Bank p → y.getMem p = s.getMem p
  trace : ∃ v u w i j, i ≤ 22 ∧ j ≤ 8 ∧ k = i+j ∧
    Runs m h s v (205+i) (499+i) 2 ∧ ThirdSeek m h s v ∧
    Runs m h v u 68 215 1 ∧ ThirdEntry m h s v u ∧
    Steps m.image u (j+21) (j+21) w ∧ ThirdReturn m u w j ∧
    Steps m.image w 18 18 y ∧ Kept w y

theorem Loaded.fourth_seek_label (r : Loaded m h seed ra sp s) :
    ∃ y k, Runs m h s y (312+k) (753+k) 3 ∧ k ≤ 30 ∧ SavedDraw y ∧
      label y 0x4bbcb8 = 0 ∧ FourthSeek m h s y k := by
  obtain ⟨v,i,front,hi,saved,zero,a⟩ := r.third_seek_label
  obtain ⟨u,run,e⟩ := a.entry r
  obtain ⟨w,j,up,hj,b⟩ := e.up a r
  have code : CodeAt m.image (seek m) TopSeek.code := mode_seek m
  have reg (i : Reg) (hi : i ∈ Reg.x2 :: FirstEntry.persistent) : w.getReg i = v.getReg i := by
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (b.regs _ (by decide)).trans (e.regs _ (by decide))
  have same (p : Word) (safe : thirdSafe p) (left : p ≠ addr 514)
      (cur : p ≠ addr 257 + 24) : w.getMem p = s.getMem p := by
    have lo := safe.1
    have hi := safe.2.1
    rw [b.keep p left cur,e.keep p (.inr (by omega)) (.inl (by omega)),a.keep p safe]
  have room : (word w (addr 257) 4).ult (word w (addr 257) 8) = true := by
    unfold word
    rw [same _ (by unfold thirdSafe; decide) (by decide) (by decide),
      same _ (by unfold thirdSafe; decide) (by decide) (by decide)]
    exact r.branch_fields.room257
  have left : word w (addr 257) 16 = addr 514 := by
    rw [word,same _ (by unfold thirdSafe; decide) (by decide) (by decide)]
    exact r.branch_fields.left257
  have root := (reg .x6 (by decide)).trans a.ref
  obtain ⟨y,down,pc,ptr,kept⟩ := descend_child code b.pc b.frame (by rw [root]; decide)
    b.mode (by unfold Span; decide) room left (by decide) b.step b.cursor
  have move (p : Word) : y.getMem p = w.getMem p := congrFun kept.mem p
  have read (p : Word) (left : p ≠ addr 514) (cur : p ≠ addr 257 + 24) :
      y.getMem p = u.getMem p := (move _).trans (b.keep p left cur)
  have cost := LeafAll.join (LeafAll.join front run) (LeafAll.steps (up.trans down))
  refine ⟨y,i+j,LeafAll.price_eq cost (by omega) (by omega) rfl,by omega,saved.move ?_,?_,
    pc,ptr,(kept.regs _ (by decide)).trans b.mode,?_,?_,?_,?_,?_,
    (kept.regs _ (by decide)).trans ((reg _ (by decide)).trans a.stack),
    (read _ (by decide) (by decide)).trans (e.tree.trans a.tree),?_,
    fun p safe tip cur => (move p).trans (same p safe tip cur),?_,
    v,u,w,i,j,hi,hj,rfl,front,a,run,e,up,b,down,kept⟩
  · intro p hp
    refine (read p ?_ ?_).trans (e.keep p (.inr ?_) (.inl ?_))
    all_goals
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl <;> decide
  · rw [label,word,read _ (by decide) (by decide),e.keep _ (by decide) (by decide)]
    exact zero
  · rw [word,move]; exact b.step
  · rw [word,move]; exact b.cursor
  · rw [word,move]; exact b.start
  · rw [move]; exact b.finish
  · obtain ⟨value,left,right,label,twin⟩ := e.record
    constructor <;> simp only [read 0x4bbe20 (by decide) (by decide),
      read 0x4bbe28 (by decide) (by decide),read 0x4bbe30 (by decide) (by decide),
      read 0x4bbe38 (by decide) (by decide)] <;> assumption
  · intro i hi
    refine Eq.trans ?_ ((reg i (List.mem_cons_of_mem _ hi)).trans (a.regs i hi))
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact kept.regs _ (by decide)
  · intro p bank
    have lo := bank.1
    rw [read p (by rintro rfl; exact absurd lo (by decide))
      (by rintro rfl; exact absurd lo (by decide)),
      e.keep p (.inr (by omega)) (.inr (by omega)),a.marks p bank]

theorem Loaded.fourth_seek_saved (r : Loaded m h seed ra sp s) :
    ∃ y k, Runs m h s y (312+k) (753+k) 3 ∧ k ≤ 30 ∧ SavedDraw y ∧ FourthSeek m h s y k := by
  obtain ⟨y,k,path,hk,d,_,tip⟩ := r.fourth_seek_label
  exact ⟨y,k,path,hk,d,tip⟩

theorem Loaded.fourth_seek (r : Loaded m h seed ra sp s) :
    ∃ y k, Runs m h s y (312+k) (753+k) 3 ∧ k ≤ 30 ∧ FourthSeek m h s y k := by
  obtain ⟨y,k,path,hk,_,tip⟩ := r.fourth_seek_saved
  exact ⟨y,k,path,hk,tip⟩

theorem FourthSeek.suffix {k : Nat} (f : FourthSeek m h s y k) :
    ∃ v i j, i ≤ 22 ∧ j ≤ 8 ∧ k = i+j ∧
      Runs m h s v (205+i) (499+i) 2 ∧ ThirdSeek m h s v ∧
      Runs m h v y (107+j) (254+j) 1 := by
  obtain ⟨v,u,w,i,j,hi,hj,hk,front,a,run,_,up,_,down,_⟩ := f.trace
  exact ⟨v,i,j,hi,hj,hk,front,a,LeafAll.price_eq
    (LeafAll.join run (LeafAll.steps (up.trans down))) (by omega) (by omega) rfl⟩

theorem FourthSeek.installed {k : Nat} (f : FourthSeek m h s y k)
    (r : Loaded m h seed ra sp s) :
    y.getReg .x6 = 0x92040 ∧ y.getReg .x2 = sp ∧ y.getMem 0xb2000 = ra ∧
      TopHash.Ports y ∧ ∃ x z, Frames.Heap 823 x z ∧
        ∀ p, installedWord p → p ≠ addr 514 → p ≠ addr 257 + 24 → y.getMem p = z.getMem p := by
  obtain ⟨v,_,_,_,_,_,_,a,_⟩ := f.suffix
  obtain ⟨port,x,z,heap,mem⟩ := a.installed r
  have reg (i : Reg) (hi : i ∈ FirstEntry.persistent) : y.getReg i = v.getReg i :=
    (f.regs i hi).trans (a.regs i hi).symm
  refine ⟨(reg _ (by decide)).trans a.ref,f.stack.trans r.stack,
    (f.keep _ (by unfold thirdSafe; decide) (by decide) (by decide)).trans r.link,
    ⟨(reg _ (by decide)).trans port.mode,(reg _ (by decide)).trans port.src,
      (reg _ (by decide)).trans port.bytes,(reg _ (by decide)).trans port.dst,
      (reg _ (by decide)).trans port.radix⟩,x,z,heap,?_⟩
  intro p ok left cur
  exact (f.keep p ok.2.2.2 left cur).trans ((a.keep p ok.2.2.2).symm.trans (mem p ok))

theorem keygen_fourth_seek (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t y i j k, Runs .keygen h s y i j 380727 ∧ i ≤ 29276819 ∧ j ≤ 87097436 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧ FourthSeek .keygen h t y k := by
  obtain ⟨t,i,j,front,hi,hj,loaded⟩ := keygen Signer.image Verifier.image sk h
  obtain ⟨y,k,path,le,out⟩ := loaded.fourth_seek
  exact ⟨t,y,_,_,k,LeafAll.join front path,by omega,by omega,loaded,out⟩

theorem signer_fourth_seek (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t y i j k, Runs .sign h s y i j 380727 ∧ i ≤ 31226811 ∧ j ≤ 89048664 ∧
      First sk h t ∧ FourthSeek .sign h t y k ∧ Retained.Range h s y 0 389340 i := by
  obtain ⟨t,i,j,front,hi,hj,loaded,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨y,k,path,le,out⟩ := Loaded.fourth_seek loaded
  exact ⟨t,y,_,_,k,LeafAll.join front path,by omega,by omega,loaded,out,
    marks.trans (Retained.skip ⟨_,3,path⟩ marks.bound out.marks)⟩
end
#print axioms ThirdEntry.up
#print axioms Loaded.fourth_seek_label
#print axioms Loaded.fourth_seek_saved
#print axioms Loaded.fourth_seek
#print axioms FourthSeek.suffix
#print axioms FourthSeek.installed
#print axioms keygen_fourth_seek
#print axioms signer_fourth_seek
end Alias29.U2752.HT3.Launch
