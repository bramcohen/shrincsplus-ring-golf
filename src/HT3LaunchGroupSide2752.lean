import HT3LaunchGroupFields2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open LeafMark (Mode Runs)
variable {m : Mode} {h : Hash} {s t u v x : MachineState}
  {seed : BitVec 128} {ra sp d a b : Word} {w ws ws' : List Word} {j : Nat}

structure Preserves (s t : MachineState) (ws : List Word) (d : Word) : Prop where
  keep : ∀ q : Word, 0x2060 ≤ q.toNat → q.toNat < d.toNat → q ∉ ws → t.getMem q = s.getMem q
  marks : ∀ q, Retained.Bank q → t.getMem q = s.getMem q

theorem Preserves.trans (first : Preserves s t ws a) (next : Preserves t u ws' b)
    (ha : d.toNat ≤ a.toNat) (hb : d.toNat ≤ b.toNat) :
    Preserves s u (ws' ++ ws) d := by
  refine ⟨?_,fun q hq => (next.marks q hq).trans (first.marks q hq)⟩
  intro q lo hi ne
  simp only [List.mem_append,not_or] at ne
  exact (next.keep q lo (by omega) ne.1).trans (first.keep q lo (by omega) ne.2)

structure Built (m : Mode) (s u v : MachineState) (w ws : List Word) (j : Nat) (d : Word) : Prop where
  pc : v.pc = loc (seek m) 18
  mode : v.getReg .x7 = 0
  frame : v.getReg .x4 = addr j
  parent : field v 20 = addr (j/2)
  start : word v (addr j) 0 = d
  finish : (TopHash.slot v).toNat = d.toNat + 32
  bounds : 2 ≤ j ∧ j < 824
  slot : slotOK d
  live : LiveHeap s v (ws ++ w)
  link : 0xb2000 ∉ ws ++ w
  preserved : Preserves u v ws d

def tipAnswer (h : Hash) (u : MachineState) := h (TopHash.packet (TopHash.tipWords u))

structure Tip (m : Mode) (h : Hash) (s u v : MachineState) (w : List Word) (j : Nat) (d : Word)
    : Prop extends Built m s u v w [addr j] j d where
  record : JoinedRecord v d 0 0 (tipAnswer h u) 1
  trace : ∃ t, Runs m h u t 68 215 1 ∧ FreshEntry m h u t (addr j) d (tipAnswer h u) ∧
    Steps m.image t 4 4 v ∧ TopTwins.Exit t v 0 (seek m + 0x238)

theorem run_tip (a : Seeking m s u w j) (r : Loaded m h seed ra sp s) (ok : tipAt w j d) :
    ∃ v, Runs m h u v 72 219 1 ∧ Tip m h s u v w j d := by
  have ready := fresh a r ok
  obtain ⟨t,path,e⟩ := ready.save h
  obtain ⟨base,_,_,_,_⟩ := ok
  obtain ⟨lo,hi,_,_,_,_,_,_,space⟩ := base
  obtain ⟨frame,before⟩ := frame_bounds (j := j) (by omega) hi
  have mode := (e.regs .x7 (by decide)).trans a.mode
  have bound := space.1
  have endBound := space.2.1
  have low := frame.lo
  have block : CodeAt m.image (seek m+0x238) TopTwins.code := mode_twins m
  have layout : TopTwins.Layout t 0 := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [e.cursor,e.slot,e.frame]
    exacts [space.2.2,by simp,(slot_span space).hi,frame.align,by omega]
  obtain ⟨v,steps,out⟩ := empty_twins layout block e.pc mode
  obtain ⟨x,scan,_,rest⟩ := out.scan
  have read (q : Word) (ne : q ≠ addr j) : v.getMem q = t.getMem q := by
    rw [rest q (by rw [e.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,bad,_⟩
    · exact same q
    · omega
  have keep (q : Word) (l : 0x2060 ≤ q.toNat) (h : q.toNat < d.toNat) (ne : q ≠ addr j) :
      v.getMem q = u.getMem q := (read q ne).trans (e.keep q (.inr l) (.inl h))
  have ptr := (out.regs .x4 (by decide)).trans e.frame
  have record : JoinedRecord t d 0 0 (tipAnswer h u) 1 := by
    have z := e.record
    exact ⟨z.lo,z.hi,z.left,z.right,by rw [Nat.mod_one]; exact z.label,z.twin⟩
  refine ⟨v,LeafAll.join path (LeafAll.steps steps),
    ⟨?_,(out.regs _ (by decide)).trans mode,ptr,?_,?_,?_,⟨lo,hi⟩,space,
      ⟨?_,?_,?_⟩,?_,⟨fun q l h ne => keep q l h (by simpa using ne),?_⟩⟩,
    record.move ?_,t,path,e,steps,out⟩
  · rw [out.pc,TopTwins.target,mode,if_pos rfl]; cases m <;> rfl
  · have eq := ready.parent
    rw [TopHash.parent,a.frame] at eq
    have plus : (addr j + 16).toNat = (addr j).toNat + 16 := by
      have d16 : (16 : Word).toNat = 16 := rfl
      rw [BitVec.toNat_add_of_lt (by omega),d16]
    rw [field,ptr]
    change (extractWord32 (v.getMem (addr j + 16)) 1).zeroExtend 64 = _
    rw [keep _ (by omega) (by omega) (by intro bad; rw [bad] at plus; omega)]; exact eq
  · have eq := ready.start
    rw [TopHash.start,a.frame] at eq
    have old := out.start
    rw [e.frame] at old
    rw [← first_eq,first,old,e.keep _ (.inr low) (.inl (by omega))]
    exact eq
  · have last := out.newEnd
    rw [e.frame,e.slot] at last
    rw [TopHash.slot,ptr,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),last]
  · have ne : 0x2008 ≠ addr j := by intro eq; rw [← eq] at low; exact absurd low (by decide)
    exact (read _ ne).trans (e.tree.trans a.live.tree)
  · intro i mem
    refine Eq.trans ?_ (a.live.regs i mem)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (out.regs _ (by decide)).trans (e.regs _ (by decide))
  · intro q l h ne
    simp only [List.cons_append,List.nil_append,List.mem_cons,not_or] at ne
    exact (keep q (by omega) (by omega) ne.1).trans (a.live.keep q l h ne.2)
  · simp only [List.cons_append,List.nil_append,List.mem_cons,not_or]
    refine ⟨?_,a.link⟩
    intro bad
    rw [← bad] at before
    exact absurd before (by decide)
  · intro q bank
    have hq := bank.1
    rw [read q (by intro bad; rw [bad] at hq; omega),
      e.keep q (.inr (by omega)) (.inr (by omega))]
  · intro q hq
    apply read
    have disjoint (off : Word) (hoff : off.toNat ≤ 24) : d + off ≠ addr j := by
      intro eq
      have same := congrArg BitVec.toNat eq
      rw [BitVec.toNat_add_of_lt (by omega)] at same
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · intro eq; rw [eq] at bound; omega
    all_goals exact disjoint _ (by decide)
end
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open LeafMark (Mode)
variable {m : Mode} {h : Hash} {s t u v x : MachineState}
  {seed : BitVec 128} {ra sp d l key : Word} {w ws : List Word} {j : Nat}

theorem siblings : ∀ i : Fin 412, let j := i.val
    addr (2*j) ^^^ 64 = addr (2*j+1) ∧ addr (2*j+1) ^^^ 64 = addr (2*j) := by
  decide +kernel

structure Waiting (u : MachineState) (j : Nat) (l key : Word) : Prop where
  step : word u (addr j) 24 = 1
  start : word u (addr (2*j)) 0 = l
  label : TopSeek.label u l = key
  slot : slotOK l

def survives (ws : List Word) (j : Nat) (l d : Word) :=
  ∀ q ∈ [addr j + 24,addr (2*j),l + 24], 0x2060 ≤ q.toNat ∧ q.toNat < d.toNat ∧ q ∉ ws

theorem Waiting.move (a : Waiting u j l key) (b : Preserves u v ws d)
    (ok : survives ws j l d) : Waiting v j l key := by
  have same (q : Word) (hq : q ∈ [addr j + 24,addr (2*j),l + 24]) : v.getMem q = u.getMem q := by
    obtain ⟨lo,hi,ne⟩ := ok q hq
    exact b.keep q lo hi ne
  refine ⟨?_,?_,?_,a.slot⟩
  · change (extractWord32 (v.getMem (addr j + 24)) 0).zeroExtend 64 = _
    rw [same _ (by simp)]; exact a.step
  · rw [← first_eq,first,same _ (by simp)]
    exact (first_eq _ _).trans a.start
  · change (extractWord32 (v.getMem (l + 24)) 0).zeroExtend 64 = _
    rw [same _ (by simp)]
    exact a.label

theorem Waiting.descend (a : Waiting u j l key) (b : Kept u v) : Waiting v j l key := by
  have same (q : Word) : v.getMem q = u.getMem q := congrFun b.mem q
  refine ⟨?_,?_,?_,a.slot⟩
  · rw [word,same]; exact a.step
  · rw [word,same]; exact a.start
  · rw [TopSeek.label,word,same]; exact a.label

def across (w : List Word) (j : Nat) := (addr j + 24) :: w

def canCross (w : List Word) (j : Nat) :=
  untouched w (addr j + 24) ∧ openRow (across w j) j

structure Crossed (m : Mode) (s u v : MachineState) (w : List Word) (j : Nat) (l : Word) : Prop where
  next : Seeking m s v (across w j) (2*j+1)
  pending : Waiting v j l 0
  keep : ∀ q, q ≠ addr j + 24 → v.getMem q = u.getMem q
  trace : ∃ x, Steps m.image u 21 21 x ∧ AfterZero (addr j) u x ∧
    Steps m.image x 18 18 v ∧ Kept x v

theorem Crossed.preserves (a : Crossed m s u v w j l) (hi : j < 412) (d : Word) :
    Preserves u v [addr j + 24] d := by
  refine ⟨fun q _ _ ne => a.keep q (by simpa using ne),?_⟩
  intro q bank
  apply a.keep
  have lo := bank.1
  have e := Frames.addr_nat (j := j) (by omega)
  have n : (24 : Word).toNat = 24 := rfl
  rintro rfl
  rw [BitVec.toNat_add_of_lt (by omega)] at lo
  omega

theorem Built.cross (a : Built m s t u w ws (2*j) l) (r : Loaded m h seed ra sp s)
    (label : TopSeek.label u l = 0) (ok : canCross (ws ++ w) j) :
    ∃ v, Steps m.image u 39 39 v ∧ Crossed m s u v (ws ++ w) j l := by
  obtain ⟨untouchedCur,room⟩ := ok
  have lo := room.1
  have hi := room.2.1
  obtain ⟨_,_,_,_,x,y,heap,mem⟩ := a.live.installed r a.link
  have par := frame_bounds (j := j) (by omega) (by omega)
  have child := frame_bounds (j := 2*j) (by omega) (by omega)
  have sibling := frame_bounds (j := 2*j+1) (by omega) (by omega)
  have parent : field u 20 = addr j := by rw [a.parent,Nat.mul_div_cancel_left _ (by decide)]
  have step : word u (addr j) 24 = 0 :=
    (live_word mem j 24 par.1.align untouchedCur).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback j (by omega) (by omega)).step)
  have c : Shared m.image (seek m) := by
    left
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have sib : addr (2*j) ^^^ 64 = addr (2*j+1) := (siblings ⟨j,hi⟩).1
  obtain ⟨v,up,pc,z⟩ := c.zero_draw a.pc a.mode parent step
    (by rw [a.frame]; exact ⟨child.1.align,child.1.hi⟩) ⟨par.1.align,par.1.hi⟩
    (by rw [a.frame,sib]; exact ⟨sibling.1.align,sibling.1.hi⟩)
    (by rw [a.frame,a.start]; exact ⟨a.slot.2.2,(slot_span a.slot).hi⟩)
  have current := Frames.addr_nat (j := j) (by omega)
  have kid := Frames.addr_nat (j := 2*j) (by omega)
  have n : (24 : Word).toNat = 24 := rfl
  have bound : (addr j + 24).toNat = (addr j).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by omega),n]
  have link : 0xb2000 ∉ across (ws ++ w) j := by
    refine fun mem => ?_
    rcases List.mem_cons.mp mem with e|old
    · rw [← e] at bound
      change 0xb2000 = _ at bound
      omega
    · exact a.link old
  have here : Seeking m s v (across (ws ++ w) j) j :=
    ⟨pc,z.frame,z.mode,link,a.live.zero z par.1⟩
  obtain ⟨u',down,next,keep⟩ := here.down r room (side := 1) (by decide) z.step z.cursor
  have waiting : Waiting v j l 0 := by
    refine ⟨z.step,?_,?_,a.slot⟩
    · have ne : addr (2*j) ≠ addr j + 24 := by
        intro eq
        rw [eq] at kid
        omega
      rw [← first_eq,first,z.keep _ ne]
      exact (first_eq _ _).trans a.start
    · have low := a.slot.1
      have ne : l + 24 ≠ addr j + 24 := fun eq =>
        (show l ≠ addr j by intro bad; rw [bad] at low; omega) ((BitVec.add_left_inj _).mp eq)
      change (extractWord32 (v.getMem (l + 24)) 0).zeroExtend 64 = _
      rw [z.keep _ ne]; exact label
  exact ⟨u',up.trans down,next,waiting.descend keep,
    fun q ne => (congrFun keep.mem q).trans (z.keep q ne),v,up,z,down,keep⟩
end
#print axioms siblings
#print axioms Waiting.move
#print axioms Waiting.descend
#print axioms Crossed.preserves
#print axioms Built.cross
end Alias29.U2752.HT3.Launch.Group
