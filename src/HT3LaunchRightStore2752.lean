import HT3LaunchRight2752

/-! The first right-child request uses leaf one's three nodes and no
extra nonce. It writes the first record at slot 0x4bbcb8. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s t u : MachineState}

def rightWords (s : MachineState) : Nat → Word
  | 0 => 0x13100 ||| (s.getMem 0x80058 <<< (40 : Nat)) |||
      (s.getMem 0x80070 <<< (41 : Nat)) ||| (s.getMem 0x80088 <<< (42 : Nat))
  | 1 => s.getMem 0x2008
  | 2 => s.getMem 0x80048
  | 3 => s.getMem 0x80050
  | 4 => s.getMem 0x80060
  | 5 => s.getMem 0x80068
  | 6 => s.getMem 0x80078
  | 7 => s.getMem 0x80080
  | _ => 0

def rightAnswer (h : Hash) (s : MachineState) := h (TopHash.packet (rightWords s))

theorem RightTip.words (r : RightTip m s t) : TopHash.tipWords t = rightWords s := by
  have mem (p : Word) : t.getMem p = s.getMem p := congrFun r.kept.mem p
  funext i
  match i with
  | 0 =>
    rw [TopHash.tipWords,TopHash.tipHeader,r.header,r.nonce,r.triple,mem,mem,mem]
    rfl
  | 1 => exact mem _
  | 2 | 3 | 4 | 5 | 6 | 7 => rw [TopHash.tipWords,r.triple,mem]; rfl
  | _+8 => rfl

structure RightEntry (m : Mode) (s u : MachineState) (a : BitVec 256) : Prop where
  pc : u.pc = seek m + 0x238
  frame : u.getReg .x4 = addr 513
  slot : u.getReg .x8 = 0x4bbcb8
  cursor : u.getReg .x16 = 0x4bbcb8
  value : (u.getMem 0x4bbcb8).toNat + 2^64 * (u.getMem 0x4bbcc0).toNat =
    a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120
  label : (extractWord32 (u.getMem 0x4bbcd0) 0).toNat = 0
  twin : extractWord32 (u.getMem 0x4bbcd0) 1 = 0
  stack : u.getReg .x2 = s.getReg .x2
  keep : ∀ p : Word, (p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) →
    (p.toNat < 0x4bbcb8 ∨ 0x4bbcd8 ≤ p.toNat) → u.getMem p = s.getMem p

private theorem record {a : BitVec 256} (r : RightTip m s t) (pc : u.pc = rightPC m + 308)
    (saved : TopHash.Saved t u a 0 0 1) : RightEntry m s u a := by
  obtain ⟨v,out,slot,e⟩ := saved
  have pos := slot.trans r.slot
  have start : TopHash.start v = 0x4bbcb8 := by
    rw [TopHash.start,out.regs _ (by decide),r.frame,out.mem _ (.inr (by decide))]
    have old := r.start
    rw [TopHash.start,r.frame] at old
    exact old
  have val := e.value
  have lab := e.label
  have twin := e.twin
  rw [pos] at val lab twin
  rw [Nat.mod_one] at lab
  refine ⟨pc.trans (by cases m <;> rfl),
    (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans r.frame),
    e.out.trans pos,e.scan.trans start,val,lab,twin,
    (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans (r.kept.regs _ (by decide))),?_⟩
  intro p away far
  exact (e.mem p (by rw [pos]; exact far)).trans
    ((out.mem p away).trans (congrFun r.kept.mem p))

theorem Loaded.right_entry (q : Loaded m h seed ra sp s) :
    ∃ u, Runs m h s u 86 233 1 ∧ RightEntry m s u (rightAnswer h s) ∧
      ∃ t, Steps m.image s 24 24 t ∧ RightTip m s t ∧ Runs m h t u 62 209 1 ∧
        TopHash.Saved t u (rightAnswer h s) 0 0 1 := by
  obtain ⟨t,steps,r⟩ := q.right_tip
  have code : CodeAt m.image (rightPC m) TopHash.code := by
    cases m with
    | keygen => exact TopHash.keygen
    | sign => exact TopHash.signerLegacy
  have sim := r.ready.saved code r.pc r.space (m := 1) (by unfold Fits; decide) r.modulus
  rw [r.words,r.nonce] at sim
  obtain ⟨u,path,here,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨62,209,1,1⟩)
    (P := fun u a => u.pc = rightPC m + 308 ∧ TopHash.Saved t u a 0 0 1)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have run : Runs m h t u 62 209 1 := path
  exact ⟨u,LeafAll.join (LeafAll.steps steps) run,record r here saved,t,steps,r,run,saved⟩

#print axioms RightTip.words
#print axioms Loaded.right_entry
end Alias29.U2752.HT3.Launch
