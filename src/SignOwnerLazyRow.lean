import SignOwnerDescent
import TopHashCode

/-! First-pass owner frames in the 2,752-byte signing image.
Number the parent by j and its next draw by n. The selected child
supplies record n/2. The other child supplies (n+1)/2 partners. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u : MachineState} {j n k i r : Nat}

def source (j n : Nat) := 2*j+n%2
def peer (j n : Nat) := 2*j+(1-n%2)
def count (n : Nat) := (n+1)/2
def record (s : MachineState) (j i : Nat) :=
  TopSeek.first s (framePtr j) + atByte (32*i)
def drawn (s : MachineState) (j n : Nat) := record s (source j n) (n/2)
def partner (s : MachineState) (j n k : Nat) := record s (peer j n) k

theorem frame_nat (lt : j < 128) : (framePtr j).toNat = 0x101000+64*j := by
  rw [framePtr,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem frame_span (lt : j < 128) : Span (framePtr j) 64 := by
  unfold Span MEMORY_BYTES
  rw [frame_nat lt]
  omega

theorem frame_ne (lo : 1 < j) (hi : j < 128) : framePtr j ≠ 0x101040 := by
  intro eq
  have z := frame_nat hi
  rw [eq,show (0x101040 : Word).toNat = 0x101040 from rfl] at z
  omega

theorem sibling (hi : j < 64) : framePtr (source j n) ^^^ 64 = framePtr (peer j n) := by
  have swap : framePtr (2*j) ^^^ 64 = framePtr (2*j+1) :=
    (show ∀ a : Fin 64, framePtr (2*a.val) ^^^ 64 = framePtr (2*a.val+1) by decide) ⟨j,hi⟩
  rcases show n%2 = 0 ∨ n%2 = 1 by omega with hn|hn
  · rw [source,peer,hn]; exact swap
  · rw [source,peer,hn,← swap,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
    rfl

theorem frame_next : framePtr (j+1) = framePtr j + 64 := by
  rw [framePtr,framePtr,atByte,atByte,Nat.mul_succ,← Nat.add_assoc,BitVec.ofNat_add]
  rfl

theorem record_add (s : MachineState) (j i r : Nat) :
    record s j (i+r) = record s j i + atByte (32*r) := by
  rw [record,record,Nat.mul_add,atByte,atByte,atByte,BitVec.ofNat_add,BitVec.add_assoc]

theorem partner_next : partner s j n (k+1) = partner s j n k + 32 := by
  rw [partner,partner,record_add]; rfl

structure Parent (s : MachineState) (j n : Nat) : Prop where
  low : 1 ≤ j
  high : j < 64
  root : s.getReg .x6 = 0x101040
  pass : s.getReg .x7 = 0
  left : word s (framePtr j) 16 = framePtr (2*j)
  step : (word s (framePtr j) 24).toNat = n

theorem Parent.span (a : Parent s j n) : Span (framePtr j) 64 :=
  frame_span (by have := a.high; omega)

theorem Parent.children (a : Parent s j n) :
    Span (framePtr (source j n)) 64 ∧ Span (framePtr (peer j n)) 64 := by
  have := a.high
  exact ⟨frame_span (by unfold source; omega),frame_span (by unfold peer; omega)⟩

theorem Parent.index (a : Parent s j n) : word s (framePtr j) 24 = atByte n := by
  rw [atByte,← a.step,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Parent.bit (a : Parent s j n) : TopSeek.side (atByte n) = atByte (n%2) := by
  have eq : (atByte n).toNat = n := a.index ▸ a.step
  apply BitVec.eq_of_toNat_eq
  rw [TopSeek.side,BitVec.toNat_and,eq,show (1 : Word).toNat = 1 from rfl,
    Nat.and_one_is_mod,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n%2 < 2^64 by omega)]

theorem Parent.select (a : Parent s j n) :
    framePtr (2*j) + TopSeek.offset (atByte n) = framePtr (source j n) ∧
    framePtr (2*j) + (TopSeek.offset (atByte n) ^^^ 64) = framePtr (peer j n) := by
  rw [TopSeek.offset,a.bit,source,peer]
  rcases show n%2 = 0 ∨ n%2 = 1 by omega with hn|hn
  · rw [hn,show (atByte 0 <<< (6:Nat)) = 0#64 from rfl,BitVec.add_zero]
    exact ⟨rfl,frame_next.symm⟩
  · rw [hn,show ((atByte 1 <<< (6:Nat)) ^^^ 64) = 0#64 from rfl,BitVec.add_zero]
    exact ⟨frame_next.symm,rfl⟩

/-- The first r records are present between START and END. -/
structure Records (s : MachineState) (j r : Nat) : Prop where
  low : 0x104000 ≤ (TopSeek.first s (framePtr j)).toNat
  align : (TopSeek.first s (framePtr j)).toNat % 8 = 0
  formed : (TopSeek.first s (framePtr j)).toNat + 32*r ≤ (word s (framePtr j) 4).toNat
  high : (word s (framePtr j) 4).toNat ≤ MEMORY_BYTES

theorem Records.addr (b : Records s j r) (le : i ≤ r) :
    (record s j i).toNat = (TopSeek.first s (framePtr j)).toNat + 32*i := by
  have bound := b.formed.trans b.high
  unfold MEMORY_BYTES at bound
  rw [record,BitVec.toNat_add,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Records.span (b : Records s j r) (lt : i < r) : TopHash.Span (record s j i) 32 := by
  have := b.low
  have := b.align
  have := b.formed.trans b.high
  constructor <;> rw [b.addr lt.le] <;> omega

structure Row (s : MachineState) (j n k : Nat) : Prop extends Parent s j n where
  input : Records s (source j n) (n/2+1)
  others : Records s (peer j n) (count n)
  seen : k ≤ count n

theorem Row.small (b : Row s j n k) : n+1 < 2^21 := by
  have bound := b.input.formed.trans b.input.high
  unfold MEMORY_BYTES at bound
  omega

theorem Row.cursor (b : Row s j n k) (le : i ≤ count n) :
    0x104000 ≤ (partner s j n i).toNat ∧ (partner s j n i).toNat ≤ MEMORY_BYTES := by
  have := b.others.low
  have := b.others.formed.trans b.others.high
  rw [partner,b.others.addr le]
  omega

theorem Row.drawn (b : Row s j n k) : TopHash.Span (drawn s j n) 32 :=
  b.input.span (by omega)

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
