import HT3LaunchGroupFields2752

/-! A fresh leaf from seek to resume, including the exact empty
twin scan. Track earlier records and the heap words touched en route. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v x : MachineState}
  {seed : BitVec 128} {ra sp d a b : Word} {w ws ws' : List Word} {j : Nat}

/-- The new frame stores are listed separately from the record area.
All earlier slots below d and the entire mark bank survive. -/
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

/-- A completed node, with its record still addressable at START. -/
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
  have block : CodeAt m.image (seek m+0x238) TopTwins.code := by
    cases m with
    | keygen => exact TopTwins.keygen
    | sign => exact TopTwins.signerLegacy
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

#print axioms Preserves.trans
#print axioms run_tip
end Alias29.U2752.HT3.Launch.Group
