import SignUpperOfferHash
import SignUpperOffer

/-! Lower tree continuations after the gate, digit decode and screen.
The callback can change the digit buffer and refusal counter. Restore
the original snapshot on every path and transfer the selected children
to the original input state. -/
namespace Alias29.U2752.Signer.Scan.Stores.UpperOffer.Callback
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {h : Tree} {s u t : MachineState} {a : BitVec 256} {x : Word}

def Unchanged (p : Word) : Prop :=
  (p.toNat < 0x42000 ∨ 0x420b0 ≤ p.toNat) ∧ p ≠ 0x18f8

def Away (p : Word) : Prop :=
  Outside p ∧ (p.toNat < 0x4000 ∨ 0x4060 ≤ p.toNat) ∧ Unchanged p

structure Returned (h : Tree) (s t : MachineState) (x : Word) : Prop where
  pc : t.pc = h.pc 22
  state : t.getReg .x2 = 0x18d0
  result : t.getReg .x10 = x
  spill : saved t = regs s
  debit : count t = count s - 1
  frame : ∀ p, Away p → t.getMem p = s.getMem p

theorem returned (out : Answered h s u a) (pc : t.pc = h.pc 22)
    (base : t.getReg .x2 = 0x18d0) (value : t.getReg .x10 = x)
    (mem : ∀ p, Unchanged p → t.getMem p = u.getMem p) : Returned h s t x := by
  refine ⟨pc,base,value,?_,?_,fun p hp => (mem p hp.2.2).trans (out.frame p hp.1 hp.2.1)⟩
  · rw [← out.spill]
    unfold saved
    repeat' rw [mem _ (by unfold Unchanged; decide)]
  · change extractWord32 (t.getMem 0xb2010) 0 = _
    rw [mem _ (by unfold Unchanged; decide)]
    exact out.debit

def Veto (s : MachineState) : Prop := (regs s).pass = 0 ∧ (regs s).twins ≠ 0

def Back (h : Tree) (t : MachineState) (x : Word) : Prop :=
  t.pc = h.link ∧ t.getReg .x10 = x

structure Resume (h : Tree) (s t : MachineState) : Prop where
  pc : t.pc = if (regs s).pass = 0 then h.seek else h.rightOut
  ctrl : t.getReg .x3 = 0xb2000
  hash : t.getReg .x5 = 0
  src : t.getReg .x10 = 0x2000
  len : t.getReg .x11 = 64
  dst : t.getReg .x12 = 0x2040
  pos : t.getMem 0x2008 = s.getMem 0xb2008

inductive Exit (h : Tree) (s t : MachineState) (x : Word) : Prop where
  | stop (four : x = 4) (exit : Back h t 4)
  | last (no : x = 0) (empty : count s - 1 = 0) (exit : Back h t 0)
  | resume (no : x = 0) (more : count s - 1 ≠ 0) (go : Resume h s t)
  | veto (yes : x = 1) (bad : Veto s) (exit : Back h t 0)
  | select (yes : x = 1) (good : ¬ Veto s)
      (exit : Back h t 1) (children : Children s (regs s) t)

structure Done (h : Tree) (s t : MachineState) (x : Word) : Prop where
  exit : Exit h s t x
  base : t.getReg .x2 = 0x18d0
  snapshot : regs t = regs s
  debit : count t = count s - 1
  frame : ∀ p, Away p → p ≠ 0x2008 → t.getMem p = s.getMem p

private theorem finish (r : Returned h s u x) (exit : Exit h s t x)
    (state : t.getReg .x2 = u.getReg .x2) (restore : regs t = saved u)
    (mem : ∀ p, p ≠ 0x2008 → t.getMem p = u.getMem p) : Done h s t x := by
  refine ⟨exit,state.trans r.state,restore.trans r.spill,?_,
    fun p hp ne => (mem _ ne).trans (r.frame _ hp)⟩
  change extractWord32 (t.getMem 0xb2010) 0 = _
  rw [mem _ (by decide)]
  exact r.debit

private theorem transferred (r : Returned h s u x) (valid : Pair (regs s))
    (children : Children u (saved u) t) : Children s (regs s) t := by
  have away {p : Word} (e : Entry p) : Away p ∧ Away (p + 8) := by
    unfold Entry at e
    have safe (q : Word) (high : 0xc0000 ≤ q.toNat) : Away q := by
      refine ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),?_⟩
      rintro rfl
      exact absurd high (by decide)
    refine ⟨safe p e.1,safe _ ?_⟩
    rw [BitVec.toNat_add,show (8:Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
    omega
  unfold Children at children
  rw [r.spill,r.frame _ (away valid.1).1,r.frame _ (away valid.1).2,
    r.frame _ (away valid.2).1,r.frame _ (away valid.2).2] at children
  exact children

private theorem same {p : Word} (eq : t.mem = u.mem) (_ : p ≠ 0x2008) :
    t.getMem p = u.getMem p := by rw [MachineState.getMem,eq]; rfl

theorem resolve (r : Returned h s u x) (ra : s.getMem 0xb2000 = h.link)
    (valid : Pair (regs s)) (choices : x = 0 ∨ x = 1 ∨ x = 4) :
    ∃ t k, Steps image u k k t ∧ k ≤ 25 ∧ Done h s t x ∧
      ∀ p, p ≠ 0x2008 → t.getMem p = u.getMem p := by
  have link := (r.frame 0xb2000 (by unfold Away Outside Unchanged; decide)).trans ra
  rcases choices with no|yes|stopCode
  · by_cases none : count s - 1 = 0
    · obtain ⟨t,e,p,x,b,g,m⟩ := last_declined r.pc link (r.result.trans no)
        (r.debit.trans none)
      exact ⟨_,_,e,by decide,finish r (.last no none ⟨p,x⟩) b g (fun _ => same m),fun _ => same m⟩
    · obtain ⟨t,k,e,le,out⟩ := resume r.pc (r.result.trans no)
        (by rw [r.debit]; exact none)
      have pos := out.pos.trans (r.frame 0xb2008 (by unfold Away Outside Unchanged; decide))
      refine ⟨_,_,e,by rw [le]; split <;> decide,
        finish r (.resume no none ⟨?_,out.ctrl,out.hash,out.src,out.len,out.dst,pos⟩)
          out.state out.snapshot out.frame,out.frame⟩
      rw [← r.spill]; exact out.pc
  · have x10 := r.result.trans yes
    have go : u.getReg .x10 ≠ 4 := by rw [x10]; decide
    have ok : u.getReg .x10 ≠ 0 := by rw [x10]; decide
    by_cases twins : Veto s
    · obtain ⟨t,e,p,x,b,g,m⟩ := veto r.pc link go ok (by rw [r.spill]; exact twins)
      exact ⟨_,_,e,by decide,finish r (.veto yes twins ⟨p,x⟩) b g (fun _ => same m),fun _ => same m⟩
    · obtain ⟨t,k,e,le,p,x,o,b,g,m⟩ := accepted r.pc link go ok
        (by rw [r.spill]; exact twins) (by rw [r.spill]; exact valid)
      exact ⟨_,_,e,by rw [le]; split <;> decide,
        finish r (.select yes twins ⟨p,x⟩ (transferred r valid o)) b g (fun _ => same m),fun _ => same m⟩
  · obtain ⟨t,e,p,x,b,g,m⟩ := stop r.pc link (r.result.trans stopCode)
    exact ⟨_,_,e,by decide,finish r (.stop stopCode ⟨p,x⟩) b g (fun _ => same m),fun _ => same m⟩

end Alias29.U2752.Signer.Scan.Stores.UpperOffer.Callback
