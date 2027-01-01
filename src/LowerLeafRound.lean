import LowerLeafHash
import LowerLeafEnd
import LowerFold

/-! The conditional lower signer mark store, branch, optional fold
operand loads and hash compose into one round. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LeafMark (Runs Ports)
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 1250000

def foldSteps (l : Layer) (d k : Nat) :=
  if d < plain l then 0 else LowerFold.steps l (d - plain l) k
def foldCycles (l : Layer) (d k : Nat) :=
  if d < plain l then 0 else LowerFold.cycles l (d - plain l) k
def roundSteps (l : Layer) (flag : Word) (d k : Nat) :=
  saveCost flag + 22 + foldSteps l d k
def roundCycles (l : Layer) (flag : Word) (d k : Nat) :=
  saveCost flag + 154 + foldCycles l d k

def foldRegs : List Reg := [.x15,.x20,.x21,.x22]
def roundRegs : List Reg := [.x13,.x14,.x15,.x20,.x21,.x22,.x24,.x29]

variable {l : Layer} {h : Hash} {s t : MachineState} {flag : Word} {d k : Nat}

private theorem route (pc : s.pc = if d < plain l then hashPC l else foldPC l)
    (digit : s.getReg .x9 = BitVec.ofNat 64 d) (step : s.getReg .x29 = BitVec.ofNat 64 k)
    (src : s.getReg .x10 = 0x2000) (ends : s.getReg .x28 = 0x6000)
    (hd : d < chains l) (hk : k < rounds l) :
    ∃ t, Steps Signer.image s (foldSteps l d k) (foldCycles l d k) t ∧ t.pc = hashPC l ∧
      RegsPreserved foldRegs s t ∧ ∀ a : Word, a.toNat < 0x2020 ∨ 0x2040 ≤ a.toNat →
        t.getMem a = s.getMem a := by
  unfold foldSteps foldCycles
  by_cases plainChain : d < plain l
  · simp only [if_pos plainChain] at pc ⊢
    exact ⟨s,.refl _,pc,.refl _ _,fun _ _ => rfl⟩
  simp only [if_neg plainChain] at pc ⊢
  have a : plain l = LowerFold.plain l := by cases l <;> rfl
  have b : rounds l = LowerFold.rounds l := by cases l <;> rfl
  have c : foldPC l = LowerFold.start l := by cases l <;> rfl
  have e : hashPC l = LowerFold.finish l := by cases l <;> rfl
  unfold chains at hd
  obtain ⟨t,r,here,regs,mem,-⟩ := LowerFold.run (l := l) (d-plain l) k (by omega)
    (by omega) (pc.trans c) (by rw [digit,← a,Nat.add_sub_of_le (by omega)]) step src ends
  exact ⟨t,r,here.trans e.symm,regs,mem⟩

def unaffected (l : Layer) (flag : Word) (i : Nat) (p : Word) :=
  awayPacket p ∧ (flag = 0 → p.toNat < buf l + 24*i ∨ buf l + 24*1134 ≤ p.toNat)

structure Turn (l : Layer) (h : Hash) (flag : Word) (d k : Nat) (s t : MachineState) : Prop where
  run : Exact h s t (roundSteps l flag d k) (roundCycles l flag d k) 1
  next : AtMark l t flag d (k+1)
  regs : RegsPreserved roundRegs s t
  saved : flag = 0 → t.getMem (markAddr l (slot l d k)) = s.getReg .x13 ∧
    t.getMem (markAddr l (slot l d k) + 8) = s.getReg .x14 ∧
    t.getMem (markAddr l (slot l d k) + 16) = s.getReg .x15
  frame : ∀ p, unaffected l flag (slot l d k) p → t.getMem p = s.getMem p
  live : ∃ a : BitVec 256, LeafMark.live t (FoldRound.result a)

theorem turn_run (h : Hash) (e : AtMark l s flag d k) (hd : d < chains l)
    (hk : k < rounds l) : ∃ t, Turn l h flag d k s t := by
  obtain ⟨u,r,pc,regs,ptr',effect⟩ := mark e hd hk.le
  rw [if_neg hk.ne] at pc
  obtain ⟨v,q,vpc,vr,vm⟩ := select_run pc ((regs _ (by decide)).trans e.digit) hd
  have same : RegsPreserved [.x24,.x20] s v := regs.trans vr (by decide) (by decide)
  obtain ⟨w,b,wpc,wr,wm⟩ := route vpc ((same _ (by decide)).trans e.digit)
    ((same _ (by decide)).trans e.step) ((same _ (by decide)).trans e.ports.input)
    ((same _ (by decide)).trans e.ends) hd hk
  have kept : RegsPreserved (.x24 :: foldRegs) s w := same.trans wr (by decide) (by decide)
  have ports : Ports w := ⟨(kept _ (by decide)).trans e.ports.mode,
    (kept _ (by decide)).trans e.ports.input,(kept _ (by decide)).trans e.ports.len,
    (kept _ (by decide)).trans e.ports.output,(kept _ (by decide)).trans e.ports.radix⟩
  obtain ⟨t,y,tpc,step,live,tr,tm⟩ := hash_run h wpc ports
  have allRegs : RegsPreserved roundRegs s t := kept.trans tr (by decide) (by decide)
  have run := Exact.trans (Exact.steps ((r.trans q).trans b)) y
  have mem (p : Word) (hp : awayPacket p) : t.getMem p = u.getMem p := by
    rw [tm p hp,wm _ (by unfold awayPacket at hp; omega),vm]
  refine ⟨t,Exact.price_eq run (by unfold roundSteps; omega) (by unfold roundCycles; omega) rfl,
    ⟨tpc,⟨(allRegs _ (by decide)).trans e.ports.mode,(allRegs _ (by decide)).trans e.ports.input,
    (allRegs _ (by decide)).trans e.ports.len,(allRegs _ (by decide)).trans e.ports.output,
    (allRegs _ (by decide)).trans e.ports.radix⟩,(allRegs _ (by decide)).trans e.ends,
    (allRegs _ (by decide)).trans e.digit,?_,(allRegs _ (by decide)).trans e.stop,
    (allRegs _ (by decide)).trans e.delta,?_⟩,allRegs,?_,?_,⟨_,live⟩⟩
  · rw [step,kept _ (by decide),e.step,BitVec.ofNat_add]
    rfl
  · rw [tr _ (by decide),wr _ (by decide),vr _ (by decide)]
    exact ptr'
  · intro hit
    have far (p : Word) (hp : p.toNat ≤ 16) : awayPacket (markAddr l (slot l d k) + p) := by
      have := buf_range l
      unfold awayPacket
      rw [mark_nat l (slot_lt hd hk.le) _ hp]
      omega
    have zero := far 0 (by decide)
    rw [add_zero] at zero
    rw [mem _ zero,mem _ (far 8 (by decide)),mem _ (far 16 (by decide))]
    exact effect.value hit
  · intro p hp
    refine (mem p hp.1).trans (effect.frame p ?_)
    intro hit
    have := hp.2 hit
    have := slot_lt hd hk.le
    omega

#print axioms turn_run
end Alias29.U2752.LowerLeaf
