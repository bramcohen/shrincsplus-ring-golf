import SignOfferUpper
import SignUpperSplit
import SignUpperScreened
import SignUpperOfferResult

/-! The gate, decoded digits and screen decision of one HT1, HT2 or
HT3 callback. The index and result depend on the pre-offer state and
the one answer to the packet. -/
namespace Alias29.U2752.Signer.Scan.Stores.UpperOffer.Callback
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.CountScreen
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {h l : Tree} {s t u : MachineState} {a : BitVec 256}

def drawn (h : Tree) (s : MachineState) (a : BitVec 256) : Prop :=
  (Draw.read a).toNat < Draw.cutoff h.idx ∧
    (Draw.read a).toNat / newNX h.idx % newCT h.idx = (s.getMem 0x18f0).toNat

instance (h : Tree) (s : MachineState) (a : BitVec 256) : Decidable (drawn h s a) := by
  unfold drawn
  infer_instance

def index (h : Tree) (a : BitVec 256) := (Draw.read a).toNat % newNX h.idx
def decoded (h : Tree) (a : BitVec 256) := unrank (layer h.idx) (index h a)

theorem small (h : Tree) (a : BitVec 256) : index h a < newNX h.idx :=
  Nat.mod_lt _ (Draw.widths _ h.lt).1

theorem drawn_iff (h : Tree) (s : MachineState) (a : BitVec 256) :
    drawn h s a ↔ ∃ e, Draw.decode h.idx (Draw.read a) = some e ∧
      e.carry = (s.getMem 0x18f0).toNat ∧ e.index = index h a ∧ e.word = decoded h a := by
  rw [Draw.decode_eq h.lt]
  by_cases hc : (Draw.read a).toNat < Draw.cutoff h.idx
  · simp [drawn,hc,index,decoded]
  · simp [drawn,hc]

def status (h : Tree) (s : MachineState) (a : BitVec 256) : Word :=
  if drawn h s a then
    if (layer h.idx).Screened (decoded h a) then 1
    else if (s.getMem 0x18f8 + 1).toNat < 14 then 0 else 4
  else 0

def refusals (h : Tree) (s : MachineState) (a : BitVec 256) : Word :=
  if drawn h s a ∧ ¬(layer h.idx).Screened (decoded h a) then s.getMem 0x18f8 + 1
  else s.getMem 0x18f8

theorem matched (out : Answered h s u a) :
    OfferUpper.Match h u ↔ drawn h s a := by
  unfold OfferUpper.Match OfferUpper.quotient drawn
  rw [OfferZero.reply out.reply,out.frame _ (by unfold Outside; decide) (by decide)]

def screen : Tree → UpperScreen.Layer
  | .one => .one | .two => .two | .three => .three

theorem passed (digits : UpperDecode.Output h t (index h a)) :
    UpperScreen.passed (screen h) (HT0Screen.digits t) ↔
      (layer h.idx).Screened (decoded h a) := by
  have valid : (layer h.idx).Valid (decoded h a) := by
    have ok := unrank_ok h.lt (small h a)
    exact ⟨ok.1,ok.2.1⟩
  have read : ∀ i : Fin ((layer h.idx).plain+9), HT0Screen.digits t i.val = decoded h a i := by
    intro i
    unfold HT0Screen.digits HT0Screen.digit HT0Screen.word
    rw [Nat.mul_comm 8]
    exact digits i
  cases h
  · exact UpperScreen.passed_iff (l := .one) valid read
  · exact UpperScreen.passed_iff (l := .two) valid read
  · exact UpperScreen.passed_iff (l := .three) valid read

private theorem table (tab : UpperDecode.Table l s)
    (mem : ∀ p : Word, 0x10000 ≤ p.toNat → p.toNat < 0x42000 →
      t.getMem p = s.getMem p) : UpperDecode.Table l t := by
  have geom := UpperDecode.geometry l
  have bounded (b : Nat) (hb : 0x10000 ≤ b ∧ b ≤ 0x28000)
      (n j : Nat) (hn : n ≤ 11) (hj : j ≤ 435) :
      t.getMem (UpperDecode.ptr b n j) = s.getMem (UpperDecode.ptr b n j) := by
    have address := UpperDecode.ptr_nat hb.2 hn hj
    apply mem <;> omega
  constructor
  · intro n hn j hj
    have cap : UpperDecode.limit (UpperDecode.base l) ≤ 435 := by cases l <;> decide
    rw [bounded (UpperDecode.base l) (by cases l <;> decide) n j hn (hj.trans cap)]
    exact tab.ordinary n hn j hj
  · intro eq j hj
    rw [bounded (UpperDecode.leftBase l) (by cases l <;> decide) 11 j (by decide) (hj.trans geom.1)]
    exact tab.narrow eq j hj

theorem table_at_split (out : Answered h s u a) (save : OfferZero.Saved u t)
    (tab : UpperDecode.Table l s) : UpperDecode.Table l t :=
  table tab fun p low high => (save.mem p).trans
    (out.frame p (by unfold Outside; omega) (by omega))

theorem Done.count_frame {x : Word} (done : Done h s t x) (p : Word)
    (low : 0x10000 ≤ p.toNat) (high : p.toNat < 0x42000) :
    t.getMem p = s.getMem p := by
  refine done.frame p ⟨by unfold Outside; omega,by omega,by omega,?_⟩ ?_
  all_goals rintro rfl; exact absurd low (by decide)

theorem Done.table {x : Word} (done : Done h s t x) (tab : UpperDecode.Table l s) :
    UpperDecode.Table l t := Callback.table tab done.count_frame

theorem digits_preserved (digits : UpperDecode.Output h u (index h a))
    (mem : ∀ p : Word, 0x42000 ≤ p.toNat → t.getMem p = u.getMem p) :
    UpperDecode.Output h t (index h a) := by
  intro i
  have width : (layer h.idx).plain + 9 ≤ 22 := by cases h <;> decide
  have size := i.isLt
  rw [mem _ (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega)]
  exact digits i

structure Decision (h : Tree) (s t : MachineState) (a : BitVec 256) : Prop where
  back : Returned h s t (status h s a)
  link : t.getReg .x1 = h.pc 22
  pad : t.getMem 0x18f8 = refusals h s a
  output : drawn h s a → UpperDecode.Output h t (index h a)

end Alias29.U2752.Signer.Scan.Stores.UpperOffer.Callback
