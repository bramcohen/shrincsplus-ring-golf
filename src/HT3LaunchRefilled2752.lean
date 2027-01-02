import HT3LaunchOffer2752
import HT3LaunchLazyTwins2752
import HT3LaunchReloadTip2752
import HT3LaunchMatched2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
section
open LeafMark (Mode)
variable {m : Mode} {h : Hash} {s u v y : MachineState}
  {a d : Word} {w : List Word} {j n : Nat}

def scanSteps (v : MachineState) (n : Nat) := TopTwins.scanCost v 0 n + 3

theorem Offered.price (b : Offered m h u v j a d 1) :
    scanSteps v 1 =
      if v.getMem a ≠ (tipAnswer h u).extractLsb' 0 64 then 9
      else if v.getMem (a+8) ≠ TopHash.high (tipAnswer h u) then 11 else 12 := by
  obtain ⟨_,_,_,_,_,_,_,parsed,_,entry⟩ := b.trace
  have lo := (entry.kept .x13 (by decide)).trans parsed.x13
  have hi := (entry.kept .x15 (by decide)).trans parsed.x15
  rw [scanSteps,TopTwins.scanCost,TopTwins.scanCost,TopTwins.missCost,
    TopTwins.slot_zero,b.cursor,lo,hi]
  split_ifs <;> first | rfl | tauto

structure Appended (m : Mode) (h : Hash) (s u v y : MachineState) (w : List Word)
    (j : Nat) (a d : Word) (n : Nat) : Prop where
  pc : y.pc = loc (seek m) 18
  frame : y.getReg .x4 = addr j
  mode : y.getReg .x7 = 0
  parent : field y 20 = addr (j/2)
  start : word y (addr j) 0 = a
  finish : (word y (addr j) 4).toNat = d.toNat + 32
  label : TopSeek.label y d = 0
  live : LiveHeap s y (addr j :: w)
  link : 0xb2000 ∉ addr j :: w
  preserved : Preserves u y [addr j] a
  above : ∀ q : Word, d.toNat+32 ≤ q.toNat → y.getMem q = u.getMem q
  offer : Offered m h u v j a d n
  twins : TopTwins.Exit v y n (seek m + 0x238)

theorem Offered.resume (b : Offered m h u v j a d n) (p : Seeking m s u w j) :
    ∃ y, Steps m.image v (scanSteps v n) (scanSteps v n) y ∧ Appended m h s u v y w j a d n := by
  have block : CodeAt m.image (seek m+0x238) TopTwins.code := mode_twins m
  obtain ⟨y,run,out⟩ := b.layout.lazy_run block b.pc b.mode
  have limits := b.input.bounds
  obtain ⟨node,top⟩ := frame_bounds (j := j) (by omega) limits.2
  have low := node.lo
  have firstBound := b.input.low.1
  have endBound := b.input.high.2.1
  have count := b.input.entries
  have n24 : (24 : Word).toNat = 24 := rfl
  obtain ⟨t,scan,_,rest⟩ := out.scan
  have read (q : Word) (ne : q ≠ addr j)
      (sep : q.toNat < a.toNat ∨ d.toNat + 32 ≤ q.toNat) : y.getMem q = v.getMem q := by
    rw [rest q (by rw [b.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_,_,_,mem⟩
    · exact same q
    have old := b.layout.slot_bound hi
    rw [b.cursor] at old
    have away (x : Word) (l : a.toNat ≤ x.toNat) (r : x.toNat ≤ d.toNat) : q ≠ x+24 := by
      intro eq
      rw [eq,BitVec.toNat_add_of_lt (by omega)] at sep
      omega
    rw [mem,b.slot,if_neg (away d (by omega) le_rfl),if_neg (away _ (by omega) (by omega))]
  have keep (q : Word) (l : 0x2060 ≤ q.toNat) (hi : q.toNat < a.toNat) (ne : q ≠ addr j) :
      y.getMem q = u.getMem q := (read q ne (.inl hi)).trans (b.keep q (.inr l) (.inl (by omega)))
  have ptr := (out.regs .x4 (by decide)).trans b.frame
  refine ⟨y,run,?_,ptr,(out.regs _ (by decide)).trans b.mode,?_,?_,?_,?_,⟨?_,?_,?_⟩,?_,
    ⟨fun q l h ne => keep q l h (by simpa using ne),?_⟩,?_,b,out⟩
  · rw [out.pc,TopTwins.target,b.mode,if_pos rfl]; cases m <;> rfl
  · have eq := b.input.parent
    rw [TopHash.parent,p.frame] at eq
    have n16 : (16 : Word).toNat = 16 := rfl
    have plus : (addr j + 16).toNat = (addr j).toNat + 16 := by
      rw [BitVec.toNat_add_of_lt (by omega),n16]
    rw [field,ptr]
    change (extractWord32 (y.getMem (addr j + 16)) 1).zeroExtend 64 = _
    rw [keep _ (by omega) (by omega) (by intro bad; rw [bad] at plus; omega)]
    exact eq
  · have eq := b.input.start
    rw [TopHash.start,p.frame] at eq
    have old := out.start
    rw [b.frame] at old
    rw [← first_eq,first,old,b.keep _ (.inr low) (.inl (by omega))]
    exact eq
  · have last := out.newEnd
    rw [b.frame,b.slot] at last
    change ((extractWord32 (y.getMem (addr j+0#64)) 1).zeroExtend 64).toNat = _
    rw [BitVec.add_zero,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),last]
  · have ne : d + 24 ≠ addr j := by
      intro eq
      have e := congrArg BitVec.toNat eq
      rw [BitVec.toNat_add_of_lt (by omega)] at e
      omega
    change (extractWord32 (y.getMem (d+24)) 0).zeroExtend 64 = _
    rw [rest _ (by rw [b.frame]; exact ne)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,_,_,_,_,mem⟩
    · rw [same]; exact b.record.zero
    · rw [mem,b.slot,if_pos rfl,(TopTwins.flag_halves _).1]
      exact b.record.zero
  · have ne : 0x2008 ≠ addr j := by intro eq; rw [← eq] at low; exact absurd low (by decide)
    exact (read _ ne (.inl (lt_of_lt_of_le (by decide) firstBound))).trans (b.tree.trans p.live.tree)
  · intro i hi
    exact (out.regs i (by
      simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((b.regs i hi).trans (p.live.regs i hi))
  · intro q l h ne
    simp only [List.mem_cons,not_or] at ne
    exact (keep q (by omega) (by omega) ne.1).trans (p.live.keep q l h ne.2)
  · simp only [List.mem_cons,not_or]
    refine ⟨?_,p.link⟩
    intro bad
    rw [← bad] at top
    exact absurd top (by decide)
  · intro q bank
    have hq := bank.1
    rw [read q (by intro bad; rw [bad] at hq; omega) (.inr (by omega)),
      b.keep q (.inr (by omega)) (.inr (by omega))]
  · intro q hq
    rw [read q (by intro bad; rw [bad] at hq; omega) (.inr hq),
      b.keep q (.inr (by omega)) (.inr hq)]
end
section
open LeafMark (Mode Runs)
variable {m : Mode} {h : Hash} {s x z y u v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

structure Refilled (m : Mode) (h : Hash) (s z y : MachineState) (k : Nat) : Prop where
  step : word y (addr 256) 24 = 2
  cursor : word y (addr 256) 28 = 0
  right : word y (addr 513) 0 = 0x4bbcb8
  marks : ∀ q, Retained.Bank q → y.getMem q = z.getMem q
  trace : ∃ u v, Steps m.image z 114 114 u ∧ Reload m s z u ∧
    TopHash.tipWords u = reloadWords s ∧ Runs m h u v 68 215 1 ∧
    Steps m.image v k k y ∧ k = scanSteps v 1 ∧
    Appended m h s u v y renewed 512 0x4bbb50 0x4bbb70 1

theorem Refilled.price (a : Refilled m h s z y k) : k = 9 ∨ k = 11 ∨ k = 12 := by
  obtain ⟨_,_,_,_,_,_,_,eq,out⟩ := a.trace
  rw [eq,out.offer.price]
  split_ifs <;> simp

theorem Prepared.refill (a : Prepared m h s x z) (r : Loaded m h seed ra sp s)
    (miss : label x 0x3c5790 ≠ label x 0x3c3030) :
    ∃ y k, Runs m h z y (182+k) (329+k) 1 ∧ Refilled m h s z y k := by
  obtain ⟨u,steps,back⟩ := a.reload r miss
  obtain ⟨v,path,offered⟩ := (back.tip r).1.offer h
  obtain ⟨y,tail,out⟩ := offered.resume back.toSeeking
  have run := LeafAll.join (LeafAll.join (LeafAll.steps steps) path) (LeafAll.steps tail)
  have cur := out.preserved.keep (addr 256+24) (by decide) (by decide) (by decide)
  refine ⟨y,scanSteps v 1,run,?_,?_,?_,?_,u,v,steps,back,back.words r,path,tail,rfl,out⟩
  · change (extractWord32 (y.getMem (addr 256+24)) 0).zeroExtend 64 = _
    rw [cur]; exact back.step
  · change (extractWord32 (y.getMem (addr 256+24)) 1).zeroExtend 64 = _
    rw [cur]; exact back.cursor
  · rw [← first_eq,first,out.preserved.keep _ (by decide) (by decide) (by decide)]
    exact back.right
  · intro q bank
    exact (out.preserved.marks q bank).trans
      (back.keep q (by rintro rfl; exact absurd bank.1 (by decide))
        (by rintro rfl; exact absurd bank.1 (by decide)))

structure Continued (m : Mode) (h : Hash) (s x z y : MachineState) (i : Nat) : Prop where
  source : Prepared m h s x z
  run : Runs m h z y i (i+147) 1
  marks : ∀ q, Retained.Bank q → y.getMem q = z.getMem q
  outcome :
    (label x 0x3c5790 ≠ label x 0x3c3030 ∧ ∃ k, i = 182+k ∧ Refilled m h s z y k) ∨
    (label x 0x3c5790 = label x 0x3c3030 ∧ i = 140 ∧ NextGroup m h s x z y)

theorem Continued.cost {i : Nat} (c : Continued m h s x z y i) :
    i = 140 ∨ i = 191 ∨ i = 193 ∨ i = 194 := by
  rcases c.outcome with ⟨_,k,eq,f⟩ | ⟨_,eq,_⟩
  · have charge := f.price
    omega
  · exact .inl eq

theorem Prepared.advance (a : Prepared m h s x z) (r : Loaded m h seed ra sp s) :
    ∃ y i, Continued m h s x z y i := by
  by_cases same : label x 0x3c5790 = label x 0x3c3030
  · obtain ⟨_,_,_,_,_,_,_,d⟩ := a.trace
    obtain ⟨y,path,next⟩ := d.next r same
    exact ⟨y,140,a,path,next.marks,.inr ⟨same,rfl,next⟩⟩
  obtain ⟨y,k,path,out⟩ := a.refill r same
  exact ⟨y,182+k,a,LeafAll.price_eq path rfl (by omega) rfl,out.marks,.inl ⟨same,k,rfl,out⟩⟩
end
#print axioms Refilled.price
#print axioms Prepared.refill
#print axioms Continued.cost
#print axioms Prepared.advance
end Alias29.U2752.HT3.Launch.Group
