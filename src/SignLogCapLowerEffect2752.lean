import SignLogCapLowerSaved2752

namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopTwins (Layout Outcome)
variable {s u t : MachineState} {n i : Nat} {b x : Word}

theorem scan_outside (h : Layout s n) (out : Outcome s u n)
    (gap : x.toNat < (s.getReg .x16).toNat ∨ (s.getReg .x8).toNat + 32 ≤ x.toNat) :
    u.getMem x = s.getMem x := by
  rcases out with ⟨_,_,mem⟩ | ⟨i,hi,_,_,_,mem⟩
  · exact mem _
  have e := h.entries
  have r := h.room
  have small : MEMORY_BYTES < 2^64 := by decide
  have old := h.slot_bound hi
  have d : (24 : Word).toNat = 24 := rfl
  have sep (p : Word) (lower : (s.getReg .x16).toNat ≤ p.toNat)
      (up : p.toNat ≤ (s.getReg .x8).toNat) : x ≠ p + 24 := by
    intro he
    have he' := congrArg BitVec.toNat he
    rw [BitVec.toNat_add_of_lt (by omega)] at he'
    omega
  rw [mem, if_neg (sep _ (by omega) le_rfl), if_neg (sep _ (by omega) (by omega))]

theorem save_outside (h : Layout s n) (a : Scanned b i s t n)
    (apart : x ≠ s.getReg .x4)
    (gap : x.toNat < (s.getReg .x16).toNat ∨ (s.getReg .x8).toNat + 32 ≤ x.toNat) :
    t.getMem x = s.getMem x := by
  obtain ⟨u,found,_,after⟩ := a.scan
  exact (after x apart).trans (scan_outside h found gap)

theorem save_flag (a : Scanned b i s t n) :
    t.getReg .x26 = s.getReg .x26 ∨ t.getReg .x26 = 1 := by
  obtain ⟨u,found,flag,_⟩ := a.scan
  rcases found with ⟨_,same,_⟩ | ⟨_,_,_,_,set,_⟩
  · exact .inl (flag.trans same)
  · exact .inr (flag.trans set)
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC)
open TopHash (start slot)
structure Effect (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = TopSeek.loc (seekPC l) 18
  regs : RegsPreserved (.x1 :: .x26 :: TopHash.clobber) s t
  flag : t.getReg .x26 = s.getReg .x26 ∨ t.getReg .x26 = 1
  startEq : start t = start s
  finish : (slot t).toNat = (slot s).toNat + 32
  tree : t.getMem 0x2008 = s.getMem 0x2008
  mem : ∀ x : Word, (x.toNat < 0x2000 ∨ 0x2060 ≤ x.toNat) →
    x ≠ s.getReg .x4 → (x.toNat < (start s).toNat ∨ (slot s).toNat + 32 ≤ x.toNat) →
    t.getMem x = s.getMem x

variable {s v t : MachineState} {l : Layer} {m n : Nat}

theorem kept (l : Layer) (s : MachineState) :
    RegsPreserved [.x1,.x8,.x9,.x16,.x19] s (resumed l (pending l s)) := by
  intro r hr
  cases r <;> first | exact absurd (by decide) hr | rfl

theorem effect (tab : HT3.Matched.Table s n m) (zero : s.getReg .x7 = 0)
    (f : TopHash.Frame s v)
    (a : Scanned (seekPC l) (matched l) (resumed l (pending l v)) t n) : Effect l s t := by
  let u := resumed l (pending l v)
  have h := moved tab f
  have frame := f.regs .x4 (by decide)
  have base : start v = start s := by
    rw [start,start,frame,f.mem _ (.inr tab.space.nodeFrame.lo)]
  have cur : u.getReg .x16 = start s := (node l h.space).1.trans base
  have dst : u.getReg .x8 = slot s := (tab.space.move f).2.1
  have reg : u.getReg .x4 = s.getReg .x4 := frame
  have mode : u.getReg .x7 = 0 := (f.regs .x7 (by decide)).trans zero
  have endReg : t.getReg .x4 = s.getReg .x4 := (a.regs .x4 (by decide)).trans reg
  have mem (x : Word) (apart : x ≠ s.getReg .x4)
      (gap : x.toNat < (start s).toNat ∨ (slot s).toNat + 32 ≤ x.toNat) :
      t.getMem x = v.getMem x := by
    have first := save_outside (layout l h) a (x := x) (by rw [reg]; exact apart)
      (by change x.toNat < (u.getReg .x16).toNat ∨ (u.getReg .x8).toNat + 32 ≤ x.toNat
          rw [cur,dst]; exact gap)
    have bound : (start s).toNat ≤ (slot s).toNat := by rw [← tab.count]; omega
    refine first.trans (away l h.space _ ?_)
    rw [(tab.space.move f).2.1]
    omega
  have lo := tab.space.nodeFrame.lo
  have before := tab.before
  refine ⟨?_,?_,?_,?_,?_,?_,fun x valid ne gap => (mem x ne gap).trans (f.mem _ valid)⟩
  · rw [a.pc,destination,mode,if_pos rfl]
  · intro r hr
    have one : r ∉ [.x16,.x19,.x26] := by
      simp only [TopHash.clobber,List.mem_cons,List.not_mem_nil] at hr ⊢; tauto
    have two : r ∉ [.x1,.x8,.x9,.x16,.x19] := by
      simp only [TopHash.clobber,List.mem_cons,List.not_mem_nil] at hr ⊢; tauto
    exact (a.regs r one).trans (((kept l v) r two).trans
      (f.regs r (by simp only [List.mem_cons] at hr; tauto)))
  · rcases save_flag a with eq|eq
    · exact .inl (eq.trans (f.regs .x26 (by decide)))
    · exact .inr eq
  · have first := a.start
    rw [start,start,endReg,← reg,first]
    have same := away l h.space (v.getReg .x4) (.inl (by have := h.space.nodeBefore; omega))
    change (extractWord32 ((pending l v).getMem (v.getReg .x4)) 0).zeroExtend 64 =
      (extractWord32 (s.getMem (v.getReg .x4)) 0).zeroExtend 64
    rw [same,frame,f.mem _ (.inr lo)]
  · have eq := a.newEnd
    rw [slot,endReg,← reg,BitVec.zeroExtend,BitVec.toNat_setWidth]
    rw [eq,dst,Nat.mod_eq_of_lt]
    have sz := tab.space.dest.hi
    have bound : MEMORY_BYTES < 2^64 := by decide
    omega
  · exact (mem _ (by intro e; rw [← e] at lo; exact absurd lo (by decide))
      (.inl (by change 0x2008 < _; omega))).trans f.tree
end

end Alias29.U2752.OwnerMatched.Meter
