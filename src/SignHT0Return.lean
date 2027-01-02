import SignHT0Callback
import SignOwnerOffer

/-! Apply the concrete owner epilogue. A successful HT0 screen may still
be vetoed by twins on the first pass. A zero result with budget resumes
the tree search after restoring the hash ports. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {h : Tree} {s u t : MachineState} {a : BitVec 256}

def Veto (s : MachineState) : Prop := (regs s).pass = 0 ∧ (regs s).twins ≠ 0

def Back (h : Tree) (t : MachineState) (x : Word) : Prop :=
  t.pc = h.link ∧ t.getReg .x10 = x

structure Resume (h : Tree) (s t : MachineState) : Prop where
  pc : t.pc = if (regs s).pass = 0 then h.seek else h.rightOut
  ctrl : t.getReg .x3 = 0x100000
  hash : t.getReg .x5 = 0
  src : t.getReg .x10 = 0x2000
  len : t.getReg .x11 = 64
  dst : t.getReg .x12 = 0x2040
  pos : t.getMem 0x2008 = s.getMem 0x100008

inductive Exit (h : Tree) (s t : MachineState) (a : BitVec 256) : Prop where
  | stop (four : status s a = 4) (exit : Back h t 4)
  | last (no : status s a = 0) (empty : count s - 1 = 0) (exit : Back h t 0)
  | resume (no : status s a = 0) (more : count s - 1 ≠ 0) (go : Resume h s t)
  | veto (yes : status s a = 1) (bad : Veto s) (exit : Back h t 0)
  | select (yes : status s a = 1) (good : ¬ Veto s)
      (exit : Back h t 1) (children : Children s (regs s) t)

structure Done (h : Tree) (s t : MachineState) (a : BitVec 256) : Prop where
  exit : Exit h s t a
  base : t.getReg .x2 = 0x18d0
  snapshot : regs t = regs s
  pad : t.getMem 0x18f8 = refusals s a
  output : drawn s a → OfferZero.Output t (decoded a)
  debit : count t = count s - 1
  frame : ∀ p, Away p → p ≠ 0x2008 → t.getMem p = s.getMem p

theorem Done.table (done : Done h s t a) (tab : OfferZero.Table s) : OfferZero.Table t := by
  intro k hk j hj
  have ptr := OfferZero.ptr_nat hk hj
  have lower : 0x28200 ≤ (OfferZero.ptr k j).toNat := by omega
  rw [done.frame _ ⟨by unfold Outside; omega, by omega,by omega,
    by intro eq; rw [eq] at lower; exact absurd lower (by decide)⟩
    (by intro eq; rw [eq] at lower; exact absurd lower (by decide))]
  exact tab _ hk _ hj

private theorem finish (r : Returned h s u a) (exit : Exit h s t a)
    (state : t.getReg .x2 = u.getReg .x2) (restore : regs t = saved u)
    (mem : ∀ p, p ≠ 0x2008 → t.getMem p = u.getMem p) : Done h s t a := by
  refine ⟨exit,state.trans r.state,restore.trans r.spill,(mem _ (by decide)).trans r.pad,
    ?_,?_,fun p hp ne => (mem _ ne).trans (r.frame _ hp)⟩
  · intro yes i
    rw [mem _ (by
      intro bad
      have e := congrArg BitVec.toNat bad
      rw [BitVec.toNat_ofNat,show (0x2008:Word).toNat = 0x2008 from rfl] at e
      omega)]
    exact r.output yes i
  · change extractWord32 (t.getMem 0x100010) 0 = _
    rw [mem _ (by decide)]
    exact r.debit

private theorem transferred (r : Returned h s u a) (valid : Pair (regs s))
    (children : Children u (saved u) t) : Children s (regs s) t := by
  have away {p : Word} (e : Entry p) : Away p ∧ Away (p + 8) := by
    unfold Entry at e
    have safe (q : Word) (high : 0x104000 ≤ q.toNat) : Away q := by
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

theorem resolve (r : Returned h s u a) (ra : s.getMem 0x100000 = h.link)
    (valid : Pair (regs s)) : ∃ t k, Steps image u k k t ∧ k ≤ 25 ∧ Done h s t a := by
  have link := (r.frame 0x100000 (by unfold Away Outside; decide)).trans ra
  have choices : status s a = 0 ∨ status s a = 1 ∨ status s a = 4 := by
    unfold status
    split_ifs <;> simp
  rcases choices with no|yes|stopCode
  · by_cases none : count s - 1 = 0
    · obtain ⟨t,e,p,x,b,g,m⟩ := last_declined r.pc link (r.result.trans no)
        (r.debit.trans none)
      exact ⟨_,_,e,by decide,finish r (.last no none ⟨p,x⟩) b g (fun _ => same m)⟩
    · obtain ⟨t,k,e,le,out⟩ := resume r.pc (r.result.trans no)
        (by rw [r.debit]; exact none)
      have pos := out.pos.trans (r.frame 0x100008 (by unfold Away Outside; decide))
      refine ⟨_,_,e,by rw [le]; split <;> decide,
        finish r (.resume no none ⟨?_,out.ctrl,out.hash,out.src,out.len,out.dst,pos⟩)
          out.state out.snapshot out.frame⟩
      rw [← r.spill]; exact out.pc
  · have x10 := r.result.trans yes
    have go : u.getReg .x10 ≠ 4 := by rw [x10]; decide
    have ok : u.getReg .x10 ≠ 0 := by rw [x10]; decide
    by_cases twins : Veto s
    · obtain ⟨t,e,p,x,b,g,m⟩ := veto r.pc link go ok (by rw [r.spill]; exact twins)
      exact ⟨_,_,e,by decide,finish r (.veto yes twins ⟨p,x⟩) b g (fun _ => same m)⟩
    · obtain ⟨t,k,e,le,p,x,o,b,g,m⟩ := accepted r.pc link go ok
        (by rw [r.spill]; exact twins) (by rw [r.spill]; exact valid)
      exact ⟨_,_,e,by rw [le]; split <;> decide,
        finish r (.select yes twins ⟨p,x⟩ (transferred r valid o)) b g (fun _ => same m)⟩
  · obtain ⟨t,e,p,x,b,g,m⟩ := stop r.pc link (r.result.trans stopCode)
    exact ⟨_,_,e,by decide,finish r (.stop stopCode ⟨p,x⟩) b g (fun _ => same m)⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
