import Uniform2752JoinResume

/-! Footprint of an arbitrary number of rows at one internal producer.
The exclusion for slots starts at the first allocated address. STEP
and CUR share a doubleword separate from START and END. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopHash (slot start)
open TopSeek (stateAddr Kept)
open JoinLoop (Updated fieldNat)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

def changes := TopSeek.scratch ++ TopHash.clobber

structure Stable (s t : MachineState) (d cap : Nat) : Prop where
  frame : t.getReg .x4 = s.getReg .x4
  regs : RegsPreserved changes s t
  base : start t = start s
  tree : t.getMem 0x2008 = s.getMem 0x2008
  keep : ∀ z : Word, z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat → z ≠ s.getReg .x4 →
    z ≠ stateAddr s → (z.toNat < d ∨ d+32*cap ≤ z.toNat) → t.getMem z = s.getMem z

variable {s u t : MachineState} {d cap a cur n m : Nat}

theorem Stable.refl (s : MachineState) (d cap : Nat) : Stable s s d cap :=
  ⟨rfl,fun _ _ => rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩

theorem Stable.trans (h : Stable s u d cap) (k : Stable u t d cap) : Stable s t d cap := by
  refine ⟨k.frame.trans h.frame,fun r hr => (k.regs r hr).trans (h.regs r hr),
    k.base.trans h.base,k.tree.trans h.tree,?_⟩
  intro z ok ne away far
  exact (k.keep z ok (by rw [h.frame];exact ne) (by rw [stateAddr,h.frame];exact away)
    far).trans (h.keep z ok ne away far)

theorem of_kept (h : Kept s t) (eq : t.getReg .x4 = s.getReg .x4) :
    Updated s t (fieldNat s 0) (fieldNat s 1) :=
  ⟨h.regs,eq,fun _ _ => by simp only [MachineState.getMem,h.mem],
    kept_field h eq _,kept_field h eq _⟩

theorem of_update (h : Updated s t a cur) (lo : 0x2060 ≤ (s.getReg .x4).toNat)
    (span : TopSeek.Span (s.getReg .x4) 64) :
    Stable s t d cap ∧ slot t = slot s := by
  have ne : s.getReg .x4 ≠ stateAddr s := by
    simpa using (show s.getReg .x4 + 0 ≠ stateAddr s from
      fun eq => (by decide : (0 : Word) ≠ 24) ((BitVec.add_right_inj _).mp eq))
  have hi := span.2
  have small : MEMORY_BYTES < 2^64 := by decide
  have mark : (stateAddr s).toNat = (s.getReg .x4).toNat+24 := by
    rw [stateAddr,BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat+24 < 2^64;omega)]
    rfl
  have sep : (0x2008 : Word) ≠ stateAddr s := by
    intro e
    rw [← e] at mark
    change 0x2008 = _ at mark
    omega
  exact ⟨⟨h.frame,fun r hr => h.regs r (fun mem => hr (List.mem_append_left _ mem)),
    by rw [start,start,h.frame,h.keep _ ne],h.keep _ sep,fun z _ _ e _ => h.keep z e⟩,
    by rw [slot,slot,h.frame,h.keep _ ne]⟩

theorem of_insert {b : Word} {k : Nat} {ans : BitVec 256}
    (h : OwnerMatched.Inserted b k s t ans n m) (keep : JoinExtend.Kept s t)
    (same : t.getReg .x26 = s.getReg .x26)
    (pos : (slot s).toNat = d+32*n) (room : n < cap) :
    Stable s t d cap ∧ (slot t).toNat = d+32*(n+1) := by
  refine ⟨⟨h.regs _ (by decide),?_,h.startEq,h.receipt.tree,?_⟩,by rw [h.endEq,pos];omega⟩
  · intro reg out
    by_cases flag : reg = .x26
    · rw [flag];exact same
    · apply h.regs
      intro mem
      rcases List.mem_append.mp mem with changed | last
      · exact out (List.mem_append_right _ changed)
      · exact flag (List.mem_singleton.mp last)
  · intro z ok ne _ far
    exact keep z ok ne (by omega)

#print axioms of_insert
#print axioms of_update
end Alias29.U2752.JoinPick
