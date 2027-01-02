import SignOfferZero
import SignHalf2752
import SignHT0Screened
import SignOwnerOfferHash

/-! Join the owner packet to the HT0 draw, both halves and the screen.
The callback decision and refusal counter are functions of the original
state and the one oracle answer. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {h : Tree} {s u t : MachineState} {a : BitVec 256}

def drawn (s : MachineState) (a : BitVec 256) : Prop :=
  (Draw.read a).toNat < Draw.cutoff 0 ∧
    (Draw.read a).toNat / newNX 0 % newCT 0 = (s.getMem 0x18f0).toNat

instance (s : MachineState) (a : BitVec 256) : Decidable (drawn s a) := by
  unfold drawn
  infer_instance

def index (a : BitVec 256) := (Draw.read a).toNat % newNX 0
def decoded (a : BitVec 256) := unrank (layer 0) (index a)

theorem drawn_iff (s : MachineState) (a : BitVec 256) :
    drawn s a ↔ ∃ e, Draw.decode 0 (Draw.read a) = some e ∧
      e.carry = (s.getMem 0x18f0).toNat ∧ e.index = index a ∧ e.word = decoded a := by
  rw [Draw.decode_eq (by decide)]
  by_cases hc : (Draw.read a).toNat < Draw.cutoff 0
  · simp [drawn,hc,index,decoded]
  · simp [drawn,hc]

def status (s : MachineState) (a : BitVec 256) : Word :=
  if drawn s a then
    if (layer 0).Screened (decoded a) then 1
    else if (s.getMem 0x18f8 + 1).toNat < 14 then 0 else 4
  else 0

def refusals (s : MachineState) (a : BitVec 256) : Word :=
  if drawn s a ∧ ¬(layer 0).Screened (decoded a) then s.getMem 0x18f8 + 1
  else s.getMem 0x18f8

def Away (p : Word) : Prop :=
  Outside p ∧ (p.toNat < 0x4000 ∨ 0x4060 ≤ p.toNat) ∧
    (p.toNat < 0x42000 ∨ 0x420a8 ≤ p.toNat) ∧ p ≠ 0x18f8

structure Returned (h : Tree) (s t : MachineState) (a : BitVec 256) : Prop where
  pc : t.pc = h.pc 22
  link : t.getReg .x1 = h.pc 22
  state : t.getReg .x2 = 0x18d0
  result : t.getReg .x10 = status s a
  pad : t.getMem 0x18f8 = refusals s a
  output : drawn s a → OfferZero.Output t (decoded a)
  spill : saved t = regs s
  debit : count t = count s - 1
  frame : ∀ p, Away p → t.getMem p = s.getMem p

private theorem table (out : Answered h s u a) (tab : OfferZero.Table s) :
    OfferZero.Table u := by
  intro k hk j hj
  have ptr := OfferZero.ptr_nat hk hj
  rw [out.frame _ (by unfold Outside; omega) (by omega)]
  exact tab _ hk _ hj

private theorem matched (out : Answered h s u a) :
    OfferZero.Match u ↔ drawn s a := by
  unfold OfferZero.Match OfferZero.quotient drawn
  rw [OfferZero.reply out.reply,out.frame _ (by unfold Outside; decide) (by decide)]

private theorem screen (digits : OfferZero.Output t (decoded a)) :
    HT0Screen.passed (HT0Screen.digits t) ↔ (layer 0).Screened (decoded a) := by
  have valid : (layer 0).Valid (decoded a) := by
    have sm : index a < newNX 0 := Nat.mod_lt _ (Draw.widths 0 (by decide)).1
    have ok := unrank_ok (l:=0) (by decide) sm
    exact ⟨ok.1,ok.2.1⟩
  apply HT0Screen.passed_iff valid
  intro i
  unfold HT0Screen.digits HT0Screen.digit HT0Screen.word
  rw [Nat.mul_comm 8]
  exact digits i

private theorem saved_eq (mem : ∀ p : Word, 0x100010 ≤ p.toNat →
    t.getMem p = u.getMem p) : saved t = saved u ∧ count t = count u := by
  constructor
  · unfold saved
    repeat' rw [mem _ (by decide)]
  · change extractWord32 (t.getMem 0x100010) 0 = _
    rw [mem _ (by decide)]
    rfl

theorem after_hash (out : Answered h s u a) (base : s.getReg .x2 = 0x18d0)
    (tab : OfferZero.Table s) :
    ∃ t d c, Steps image u d c t ∧ Returned h s t a ∧ c ≤ 12200 ∧
      (¬ drawn s a → c ≤ 73) ∧
      (drawn s a → c ≤ 3500 + 20*(OfferZero.selected (index a)).1) := by
  have hpad : u.getMem 0x18f8 = s.getMem 0x18f8 :=
    out.frame _ (by unfold Outside; decide) (by decide)
  have body : OfferZero.Half := HalfDecode.decode
  obtain ⟨w,d,c,e,le,x2,miss|hit⟩ := OfferZero.run body out.pc out.dst
    (out.state.trans base) (table out tab)
  · obtain ⟨no,cost,pc,link,zero,mem⟩ := miss
    have none := mt (matched out).mpr no
    rw [out.link] at pc
    have sb := saved_eq (t:=w) (u:=u) (fun i _ => mem i)
    refine ⟨_,_,_,e,⟨?_,link.trans out.link,x2,?_,?_,fun hn => (none hn).elim,
      sb.1.trans out.spill,sb.2.trans out.debit,
      fun p hp => (mem p).trans (out.frame p hp.1 hp.2.1)⟩,by omega,
      fun _ => cost,fun hn => (none hn).elim⟩
    · exact pc.trans (by cases h <;> rfl)
    · rw [status,if_neg none]; exact zero
    · rw [refusals,if_neg (fun z => none z.1),mem,hpad]
  obtain ⟨yes,cost,z,digits⟩ := hit
  have good := (matched out).mp yes
  have idx : OfferZero.rank u = index a := by
    rw [OfferZero.rank, OfferZero.reply out.reply]; rfl
  rw [idx] at digits cost
  have eq := screen (a:=a) digits
  have ra : w.getReg .x31 = h.pc 22 :=
    (show w.getReg .x31 = u.getReg .x1 from z.link).trans out.link
  obtain ⟨t,f,last⟩ := HT0Screen.run z.pc x2 (by rw [ra]; cases h <;> decide)
  have keep (p : Word) (ne : p ≠ 0x18f8) : t.getMem p = w.getMem p := by
    rw [last.mem,if_neg (fun r => ne r.1)]
  have spill : ∀ p : Word, 0x100010 ≤ p.toNat → t.getMem p = u.getMem p := by
    intro p high
    exact (keep p (by rintro rfl; exact absurd high (by decide))).trans (z.mem p (by omega))
  have sb := saved_eq spill
  have unchanged : w.getMem 0x18f8 = s.getMem 0x18f8 :=
    (z.mem _ (by decide)).trans hpad
  have bound := HT0Screen.cost_le (HT0Screen.digits w)
  refine ⟨_,_,_,e.trans f,⟨last.pc.trans ra,last.link.trans ra,last.base.trans x2,
    ?_,?_,?_,sb.1.trans out.spill,sb.2.trans out.debit,?_⟩,
    by omega,fun bad => (bad good).elim,fun _ => by omega⟩
  · simp only [last.result,HT0Screen.answer,status,if_pos good,eq,unchanged]
  · simp only [last.mem,refusals,eq,unchanged,good,true_and]
  · intro _ i
    rw [keep _ (by
      intro bad
      have h := congrArg BitVec.toNat bad
      rw [BitVec.toNat_ofNat, show (0x18f8:Word).toNat = 0x18f8 from rfl] at h
      omega)]
    exact digits i
  · intro p hp
    exact (keep p hp.2.2.2).trans ((z.mem p hp.2.2.1).trans (out.frame p hp.1 hp.2.1))

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
