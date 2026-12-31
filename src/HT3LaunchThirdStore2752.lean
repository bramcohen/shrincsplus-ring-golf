import HT3LaunchThird2752

/-! Execute the nonce-zero third tip with the same answer function
as the loader. Read every packet word from the earlier seek on
frame 256 and keep the exact four-doubleword record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {seed : BitVec 128} {ra sp : Word}

/-- The base state is the first seek on frame 256, two HASH calls
before the seek on frame 514. -/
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

#print axioms ThirdTip.words
#print axioms ThirdSeek.entry
end Alias29.U2752.HT3.Launch
