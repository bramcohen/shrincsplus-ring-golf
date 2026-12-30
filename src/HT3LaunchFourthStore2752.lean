import HT3LaunchFourthTip2752

/-! Save a fresh zero-nonce tip with the loader's answer function.
For frame 515, recover all eight request words from the first seek on frame 256. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek (Kept)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

variable {node par buf head dest : Word}

/-- A complete 32-byte tip record. Both children, the label and
the twin field are zero for the first draw with modulus one. -/
structure TipRecord (u : MachineState) (dest : Word) (a : BitVec 256) : Prop where
  lo : u.getMem dest = a.extractLsb' 0 64
  hi : u.getMem (dest + 8) = TopHash.high a
  value : (u.getMem dest).toNat + 2^64 * (u.getMem (dest + 8)).toNat =
    a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120
  left : extractWord32 (u.getMem (dest + 16)) 0 = 0
  right : extractWord32 (u.getMem (dest + 16)) 1 = 0
  label : (extractWord32 (u.getMem (dest + 24)) 0).toNat = 0
  twin : extractWord32 (u.getMem (dest + 24)) 1 = 0

structure FreshEntry (m : Mode) (h : Hash) (v u : MachineState)
    (node dest : Word) (a : BitVec 256) : Prop where
  pc : u.pc = seek m + 0x238
  frame : u.getReg .x4 = node
  slot : u.getReg .x8 = dest
  cursor : u.getReg .x16 = dest
  record : TipRecord u dest a
  regs : ∀ i ∈ Reg.x2 :: Reg.x7 :: FirstEntry.persistent, u.getReg i = v.getReg i
  tree : u.getMem 0x2008 = v.getMem 0x2008
  keep : ∀ p : Word, (p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) →
    (p.toNat < dest.toNat ∨ dest.toNat + 32 ≤ p.toNat) → u.getMem p = v.getMem p
  trace : ∃ t, Steps m.image v 6 6 t ∧ t.pc = rightPC m ∧ Kept v t ∧
    TopHash.tipWords t = TopHash.tipWords v ∧ Runs m h t u 62 209 1 ∧
    TopHash.Saved t u a 0 0 1

theorem FreshTip.save (tip : FreshTip m v node par buf head dest) (h : Hash) :
    ∃ u, Runs m h v u 68 215 1 ∧
      FreshEntry m h v u node dest (h (TopHash.packet (TopHash.tipWords v))) := by
  obtain ⟨t,steps,pc,ptr,kept,ready,room,modulus,nonce,words⟩ := tip.enter
  have code : CodeAt m.image (rightPC m) TopHash.code := by
    cases m with
    | keygen => exact TopHash.keygen
    | sign => exact TopHash.signerLegacy
  have sim := ready.saved code pc room (m := 1) (by unfold Fits; decide) modulus
  rw [words,nonce] at sim
  obtain ⟨u,path,here,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨62,209,1,1⟩)
    (P := fun u a => u.pc = rightPC m + 308 ∧ TopHash.Saved t u a 0 0 1)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have run : Runs m h t u 62 209 1 := path
  obtain ⟨w,out,slot,e⟩ := saved
  have frame := ptr.trans tip.frame.symm
  have eq (p : Word) : t.getMem p = v.getMem p := congrFun kept.mem p
  have pos : TopHash.slot w = dest := by
    rw [slot,TopHash.slot,frame,eq]; exact tip.slot
  have start : TopHash.start w = dest := by
    rw [TopHash.start,out.regs _ (by decide),out.mem _ (.inr room.nodeFrame.lo),frame,eq]
    exact tip.start
  have lo := e.lo
  have hi := e.hi
  have val := e.value
  have lab := e.label
  have twin := e.twin
  have left := e.left
  have right := e.right
  rw [pos] at lo hi val lab twin left right
  rw [Nat.mod_one] at lab
  refine ⟨u,LeafAll.join (LeafAll.steps steps) run,here.trans (by cases m <;> rfl),
    (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans ptr),
    e.out.trans pos,e.scan.trans start,⟨lo,hi,val,left,right,lab,twin⟩,?_,?_,?_,
    t,steps,pc,kept,words,run,w,out,slot,e⟩
  · intro reg hr
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (e.kept _ (by decide)).trans ((out.regs _ (by decide)).trans (kept.regs _ (by decide)))
  · exact (e.mem _ (.inl (by rw [slot]; exact lt_of_lt_of_le (by decide) room.dest.lo))).trans
      (out.tree.trans (eq _))
  · intro p away far
    exact (e.mem p (by rw [pos]; exact far)).trans ((out.mem p away).trans (eq p))

def fourthWords (s : MachineState) : Nat → Word
  | 0 => 0x33100 ||| (s.getMem 0x800e8 <<< (40 : Nat)) |||
      (s.getMem 0x80100 <<< (41 : Nat)) ||| (s.getMem 0x80118 <<< (42 : Nat))
  | 1 => s.getMem 0x2008
  | 2 => s.getMem 0x800d8
  | 3 => s.getMem 0x800e0
  | 4 => s.getMem 0x800f0
  | 5 => s.getMem 0x800f8
  | 6 => s.getMem 0x80108
  | 7 => s.getMem 0x80110
  | _ => 0

def fourthAnswer (h : Hash) (s : MachineState) := h (TopHash.packet (fourthWords s))

theorem FourthSeek.words (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) :
    TopHash.tipWords v = fourthWords s := by
  have tip := a.fresh r
  have mem (p : Word) (safe : thirdSafe p ∧ p ≠ addr 514 ∧ p ≠ addr 257 + 24) :
      v.getMem p = s.getMem p := a.keep p safe.1 safe.2.1 safe.2.2
  funext i
  match i with
  | 0 =>
    rw [TopHash.tipWords,TopHash.tipHeader,tip.header,tip.nonce,tip.triple,
      mem _ (by unfold thirdSafe; decide),mem _ (by unfold thirdSafe; decide),
      mem _ (by unfold thirdSafe; decide)]
    rfl
  | 1 => exact a.tree
  | 2 | 3 | 4 | 5 | 6 | 7 =>
    rw [TopHash.tipWords,tip.triple,mem _ (by unfold thirdSafe; decide)]
    rfl
  | _+8 => rfl

theorem FourthSeek.entry (a : FourthSeek m h s v k) (r : Loaded m h seed ra sp s) :
    ∃ u, Runs m h v u 68 215 1 ∧
      FreshEntry m h v u (addr 515) 0x4bbf88 (fourthAnswer h s) := by
  have run := (a.fresh r).save h
  rw [a.words r] at run
  exact run

#print axioms FreshTip.save
#print axioms FourthSeek.words
#print axioms FourthSeek.entry
end Alias29.U2752.HT3.Launch
