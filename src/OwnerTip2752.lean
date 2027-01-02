import OwnerTipScan2752

/-! The returned root's label, scan and continuation in each owner tree. -/

namespace Alias29.U2752.Signer.OwnerTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000

variable {im : Image} {s t : MachineState} {p : Word} {a b f n k v : Nat}

theorem small (h : n ≤ 2^24) : (w n).toNat = n :=
  bv_ofNat_toNat_of_lt (by omega)

theorem read_same (s : MachineState) (n : Nat) (hv : v < 2^32) :
    read (store s n v) n = v := by
  rw [read, store, getWord32_setWord32_same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem read_other (s : MachineState) (v : Nat) (hn : Valid n) (hk : Valid k) (ne : n ≠ k) :
    read (store s n v) k = read s k := by
  unfold Valid at hn hk
  have an := small (by omega : n ≤ 2^24)
  have ak := small (by omega : k ≤ 2^24)
  have diff : w n ≠ w k := by intro h; rw [h, ak] at an; omega
  rw [read, store, getWord32_setWord32_ne _ _ _ _ (by rw [an]; exact hn.1)
    (by rw [ak]; exact hk.1) diff]
  rfl

theorem mem_other (s : MachineState) (v : Nat) (hn : Valid n) (z : Word)
    (hz : z.toNat + 8 ≤ n ∨ n + 4 ≤ z.toNat) :
    (store s n v).getMem z = s.getMem z := by
  unfold Valid at hn
  apply MachineState.getMem_setMem_ne
  intro eq
  rw [eq, alignToDword_toNat, small (by omega : n ≤ 2^24)] at hz
  omega

def byte (s : MachineState) := (s.getReg .x15 &&& 255#64).toNat

def label (s : MachineState) (b : Nat) := store (store s (b+24) (byte s)) (b+28) 0

private theorem init (hc : CodeAt im p code) (pc : s.pc = atPC p 7)
    (ptr : s.getReg .x8 = w b) (al : b%8 = 0) (ok : b+32 ≤ 2^24) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = atPC p 10 ∧
      RegsPreserved [.x18] s t ∧ t.mem = (label s b).mem := by
  have mask := nextPC hc 7 (inst := .ANDI .x18 .x15 255)
    (t := s.setReg .x18 (s.getReg .x15 &&& 255#64)) pc rfl rfl rfl
  let u := (s.setReg .x18 (s.getReg .x15 &&& 255#64)).setPC (atPC p 8)
  have tag := nextPC hc 8 (s := u) rfl
    (save u .x8 .x18 24 ptr (k := 24) rfl ⟨by omega,by omega⟩) rfl rfl
  let v := (store u (b+24) (byte s)).setPC (atPC p 9)
  have clear := nextPC hc 9 (s := v) rfl
    (save v .x8 .x0 28 ptr (k := 28) rfl ⟨by omega,by omega⟩) rfl rfl
  refine ⟨_,(mask.trans tag).trans clear,rfl,?_,rfl⟩
  intro r hr
  cases r <;> first | exact absurd (by decide) hr | rfl

def resumePC (p : Word) := p - 188
def seekPC (p : Word) := p - 260

def dispatch (s : MachineState) (p : Word) :=
  if s.getReg .x7 = 0 then resumePC p else seekPC p

def exitCost (s : MachineState) := if s.getReg .x7 = 0 then 3 else 4

private theorem advance (hc : CodeAt im p code) (pc : s.pc = atPC p 21)
    (ptr : s.getReg .x8 = w b) (frame : s.getReg .x4 = w f)
    (ok : Valid (f+4)) (room : b+32 ≤ 2^24) :
    ∃ t, Steps im s (exitCost s) (exitCost s) t ∧ t.pc = dispatch s p ∧
      RegsPreserved [.x8] s t ∧ t.getReg .x8 = w (b+32) ∧
      t.mem = (store s (f+4) (b+32)).mem := by
  have move := nextPC hc 21 (inst := .ADDI .x8 .x8 32)
    (t := s.setReg .x8 (w (b+32))) pc (by
      rw [classify_sound (m := .alu .x8 .add (.reg .x8) (.imm (w 32))) rfl, Micro.exec,
        Src.eval, Src.eval, BinOp.eval,ptr,bv_ofNat_add]) rfl rfl
  let u := (s.setReg .x8 (w (b+32))).setPC (atPC p 22)
  have put := nextPC hc 22 (s := u) rfl (save u .x4 .x8 4 frame (k := 4) rfl ok) rfl rfl
  rw [show u.getReg .x8 = w (b+32) from rfl,small room] at put
  let v := (store u (f+4) (b+32)).setPC (atPC p 23)
  have branch : Steps im v 1 1 (v.setPC (if s.getReg .x7 = 0 then resumePC p else atPC p 24)) := by
    refine single hc 23 (inst := .BEQ .x7 .x0 (-280)) rfl ?_ rfl rfl
    rw [classify_sound (m := .branch .eq .x7 .x0 (-280)) rfl, Micro.exec,CmpOp.eval,
      show v.pc = atPC p 23 from rfl, plus, if_congr beq_iff_eq rfl rfl,
      show atPC p 23 + (-280) = resumePC p by
        unfold atPC resumePC; rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl]
    rfl
  have kept : RegsPreserved [.x8] s v := by
    intro r hr
    cases r <;> first | exact absurd (by decide) hr | rfl
  unfold exitCost dispatch
  split
  · next h =>
    rw [if_pos h] at branch
    exact ⟨_, (move.trans put).trans branch,rfl,fun r hr => kept r hr,rfl,rfl⟩
  · next h =>
    rw [if_neg h] at branch
    let y := v.setPC (atPC p 24)
    have jump : Steps im y 1 1 (y.setPC (seekPC p)) := by
      refine single hc 24 (inst := .JAL .x0 (-356)) rfl ?_ rfl rfl
      change some (y.setPC (atPC p 24 + signExtend21 (-356))) = _
      unfold atPC seekPC; rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
    exact ⟨_, ((move.trans put).trans branch).trans jump,rfl,fun r hr => kept r hr,rfl,rfl⟩

def lookup (s : MachineState) (a n : Nat) :=
  search s.mem (s.getReg .x15) (s.getReg .x16) a n

def output (s : MachineState) (f a n : Nat) :=
  let b := a+32*n
  store (mark (label s b) b (lookup s a n).found) (f+4) (b+32)

def cost (s : MachineState) (a n : Nat) := 3 + (lookup s a n).cost + exitCost s

theorem cost_bound : cost s a n ≤ 7*n+9 := by
  have bound : (lookup s a n).cost ≤ 7*n+2 := search_bound
  unfold cost exitCost
  split <;> omega

structure Returned (s : MachineState) (p : Word) (f a n : Nat) : Prop where
  pc : s.pc = p+28
  frame : s.getReg .x4 = w f
  dst : s.getReg .x8 = w (a+32*n)
  start : s.getReg .x9 = w a
  align : f%8 = 0
  records : a%8 = 0
  apart : f+64 ≤ a
  room : a+32*n+32 ≤ 2^24

/-- Connecting a menu return only needs the return address and three
preserved registers. The returned root lives in x15 and x16. -/
theorem Calling.returned {u : MachineState} (c : Calling s u p f a n)
    (r : Ready s f a n) (pc : t.pc = u.getReg .x1 &&& ~~~1#64)
    (even : (p+28) &&& ~~~1#64 = p+28)
    (frame : t.getReg .x4 = u.getReg .x4) (dst : t.getReg .x8 = u.getReg .x8)
    (start : t.getReg .x9 = u.getReg .x9) : Returned t p f a n :=
  ⟨by rw [pc,c.link,even],frame.trans ((c.keep _ (by decide)).trans r.ptr),
    dst.trans c.dst,start.trans c.start,r.align,r.records,r.apart,r.room⟩

structure Done (s t : MachineState) (p : Word) (f a n : Nat) : Prop where
  pc : t.pc = dispatch s p
  keep : RegsPreserved [.x8,.x9,.x18,.x26] s t
  dst : t.getReg .x8 = w (a+32*n+32)
  twins : t.getReg .x26 = flag s (lookup s a n).found
  mem : t.mem = (output s f a n).mem

private theorem store_congr (e : t.mem = s.mem) (a v : Nat) :
    (store t a v).mem = (store s a v).mem := by
  simp only [store, MachineState.setWord32,MachineState.setMem,MachineState.getMem,e]

private theorem older (s : MachineState) (al : a%8 = 0) (ok : a+32*n+32 ≤ 2^24)
    (z : Word) (hz : z.toNat < a+32*n) :
    (label s (a+32*n)).mem z = s.mem z := by
  unfold label
  exact (mem_other _ _ ⟨by omega,by omega⟩ z (by omega)).trans
    (mem_other _ _ ⟨by omega,by omega⟩ z (by omega))

/-- From the menu return through the updated END and the branch to resume
or seek. The initial x26 is carried through if no match is found. -/
theorem finish (hc : CodeAt im p code) (r : Returned s p f a n) :
    ∃ t, Steps im s (cost s a n) (cost s a n) t ∧ Done s t p f a n := by
  have al := r.records
  have sep := r.apart
  have room := r.room
  have fa := r.align
  obtain ⟨u, first, begin', keep, mem⟩ := init hc r.pc r.dst (by omega) room
  have scan' := scan hc begin' ((keep _ (by decide)).trans r.start)
    ((keep _ (by decide)).trans r.dst) al room (keep _ (by decide)) (keep _ (by decide))
  have same : search u.mem (s.getReg .x15) (s.getReg .x16) a n = lookup s a n := by
    rw [mem]
    exact search_congr (fun z _ hz => older s al room z hz) (by omega)
  dsimp only at scan'
  rw [same] at scan'
  obtain ⟨v, middle, end', regs, twins, mem'⟩ := scan'
  have both : RegsPreserved [.x9,.x18,.x26] s v :=
    keep.trans regs (by decide) (fun _ h => h)
  obtain ⟨t, last, done, rest, dst, result⟩ :=
    advance hc end' ((both _ (by decide)).trans r.dst) ((both _ (by decide)).trans r.frame)
      ⟨by omega,by omega⟩ room
  have branch := both .x7 (by decide)
  unfold exitCost at last
  unfold dispatch at done
  rw [branch] at last done
  refine ⟨t,(first.trans middle).trans last,done,both.trans rest (by decide) (by decide),
    dst,?_,result.trans (store_congr (mem'.trans (mark_congr mem _ _)) _ _)⟩
  rw [rest _ (by decide), twins]
  cases (lookup s a n).found with
  | none => exact keep .x26 (by decide)
  | some _ => rfl

#print axioms finish

end Alias29.U2752.Signer.OwnerTip
