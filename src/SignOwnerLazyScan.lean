import SignOwnerLazyEntry

/-! Load a first-pass draw from either entry and expose the untranslated
record indices through the partner loop. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u : MachineState} {j n k i r : Nat}

structure Loaded (h : Height) (s t : MachineState) (j n k : Nat) : Prop extends Kept s t where
  pc : t.pc = loc h.seek 39
  ptr : t.getReg .x4 = framePtr j
  step : t.getReg .x13 = atByte n
  side : t.getReg .x14 = atByte (n%2)
  cursor : t.getReg .x16 = partner s j n k
  draw : t.getReg .x20 = drawn s j n
  key : t.getReg .x21 = label s (drawn s j n)
  stop : t.getReg .x22 = partner s j n (count n)

private theorem AtRow.disp (a : AtRow h s t j n k) (b : Row s j n k) :
    displacement t = atByte (32*(n/2)) := by
  have := b.small
  apply BitVec.eq_of_toNat_eq
  rw [displacement,a.step,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,atByte,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2^64 by omega),atByte,BitVec.toNat_ofNat]
  omega

private theorem AtRow.stop (a : AtRow h s t j n k) (b : Row s j n k) :
    limit t = partner s j n (count n) := by
  have bit : (atByte (n%2) <<< (5:Nat)) = atByte (32*(n%2)) := by
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with hn|hn <;> rw [hn] <;> rfl
  have addr : startAt t .x8 = TopSeek.first s (framePtr (peer j n)) := by
    rw [startAt,a.other,TopSeek.first,MachineState.getMem,a.mem]; rfl
  rw [limit,addr,a.disp b,a.side,bit,partner,show count n = n/2+n%2 by unfold count; omega,
    record_add]
  rfl

theorem AtRow.load (a : AtRow h s t j n k) (b : Row s j n k) :
    ∃ u, Steps image t 10 10 u ∧ Loaded h s u j n k := by
  obtain ⟨v,test,here,d⟩ := h.site.shared.range a.pc
    (by rw [a.other]; exact b.children.2) (by rw [a.draw]; exact b.children.1)
  have lazy : batch t = false := by rw [batch,a.regs _ (by decide),b.pass]; rfl
  rw [rowCost,lazy] at test
  rw [rowPC,lazy] at here
  have dr : v.getReg .x20 = drawn s j n := by
    rw [d.drawPtr,current,a.disp b,startAt,a.draw,TopSeek.first,MachineState.getMem,a.mem]
    rfl
  have stop : v.getReg .x22 = partner s j n (count n) := by
    rw [d.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),a.stop b]
  obtain ⟨u,scan,pc,keep,ptr,step,side,cur,node,key,last⟩ := h.site.shared.scan here
    (by rw [dr]; exact ⟨b.drawn.align,b.drawn.hi⟩)
  have shared := a.toKept.trans d.toKept
  rw [dr,label,word,MachineState.getMem,shared.mem] at key
  exact ⟨u,test.trans scan,shared.trans keep,pc,ptr.trans (d.frame.trans a.ptr),
    step.trans (d.step.trans a.step),side.trans (d.side.trans a.side),
    cur.trans (d.cursor.trans a.cursor),node.trans dr,key,last.trans stop⟩

def equal (s : MachineState) (j n i : Nat) :=
  label s (drawn s j n) = label s (partner s j n i)

def missed (s : MachineState) (j n k r : Nat) := ∀ i < r, ¬ equal s j n (k+i)

theorem Loaded.slot (a : Loaded h s t j n k) (i : Nat) :
    TopSeek.slot t i = partner s j n (k+i) := by
  rw [TopSeek.slot,a.cursor,partner,partner,record_add]
  rfl

theorem Loaded.present (a : Loaded h s t j n k) (b : Row s j n k) (lt : k+i < count n) :
    Present t i := by
  have valid := b.others.span lt
  rw [Present,a.slot,a.stop]
  refine ⟨?_,valid.align,valid.hi⟩
  rw [BitVec.ult,decide_eq_true_eq,partner,partner,b.others.addr lt.le,b.others.addr le_rfl]
  omega

theorem Loaded.test (a : Loaded h s t j n k) (i : Nat) :
    t.getReg .x21 = label t (TopSeek.slot t i) ↔ equal s j n (k+i) := by
  rw [a.key,a.slot,label,label,word,word,MachineState.getMem,MachineState.getMem,a.mem]
  rfl

theorem Loaded.skip (a : Loaded h s t j n k) (b : Row s j n k) (le : k+r ≤ count n)
    (none : missed s j n k r) : Skipped t r :=
  fun i hi => ⟨a.present b (by omega),fun eq => none i hi ((a.test i).mp eq)⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
