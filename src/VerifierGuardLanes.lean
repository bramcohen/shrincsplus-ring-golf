import VerifierUnaryLoop

/-! The guard starts 13 lanes above its digit. Once the first call
has run, the unsigned serial is at most the special mark. Every
following decrement therefore selects radix 131. -/
namespace Alias29.U2752.Verifier.Unary
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000

open Forward (header serial firstSerial firstRadix firstQuery)
attribute [local irreducible] Forward.item serial

variable {s t : MachineState} {hd b lim : Word} {x : Node} {n : Nat}

def ordinary (h : Hash) (hd b : Word) : Nat → Node → Node
  | 0, x => x
  | n+1, x => ordinary h hd b n (decode (h (query hd (tag b n) x)) 131)

/-- Also applies to later rows whose largest lane is below x24. -/
theorem before_limit (below : b.toNat + 256*n ≤ lim.toNat) (h : Hash) (hd : Word) (x : Node) :
    extras b lim n = 0 ∧ chain h hd b lim n x = ordinary h hd b n x := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have ne : tag b n ≠ lim := by
      have := lim.isLt
      intro e
      have eq := congrArg BitVec.toNat e
      rw [tag_nat (by omega)] at eq
      omega
    rw [extras,extra,if_neg ne,Nat.zero_add,chain,ordinary,edge,radix,if_neg ne]
    exact ih (by omega) _

theorem Front.below (f : Front s hd b lim n x)
    (bound : b.toNat + 256*n ≤ lim.toNat) (h : Hash) :
    ∃ t, Run h s t (27*n) (29*n) n ∧
      Front t hd b lim 0 (ordinary h hd b n x) ∧ Keep s t := by
  have fit := Nat.lt_of_le_of_lt bound lim.isLt
  obtain ⟨t,r,e,k⟩ := f.loop fit h
  obtain ⟨d,hx⟩ := before_limit bound h hd x
  rw [d,Nat.add_zero,Nat.add_zero] at r
  rw [hx] at e
  exact ⟨t,r,e,k⟩

def digit (s : MachineState) := (s.getByte 5166).toNat
def count (s : MachineState) := digit s + 13
def mark (s : MachineState) := serial s + 8704
def bonus (s : MachineState) : Nat := if s.getByte 5166 = 22 then 1 else 0
def seed (s : MachineState) : Node := ⟨s.getMem 8192,s.getMem 8200,s.getMem 8208⟩

def result (h : Hash) (s : MachineState) :=
  ordinary h (header s) (serial s) (digit s+12) (decode (h (firstQuery s)) (firstRadix s))

private theorem room (col : BitVec 16) :
    ((45#64 <<< (26 : Nat)) + (col.zeroExtend 64 <<< (14 : Nat)) + 256#64).toNat +
      256*35 < 2^64 := by
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.zeroExtend,
    BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  have := col.isLt
  omega

theorem serial_room (s : MachineState) : (serial s).toNat + 256*35 < 2^64 := by
  unfold serial
  exact room (extractHalfword (Forward.item s 45) 0)

private theorem offset (b : Word) (d : BitVec 8) (k : Nat) :
    tag b (d.toNat+k) = b + ((d.zeroExtend 64 + BitVec.ofNat 64 k) <<< (8 : Nat)) := by
  apply congrArg (b + ·)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,BitVec.toNat_add,BitVec.zeroExtend,
    BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_add_mod,Nat.add_mod_mod,
    Nat.shiftLeft_eq,Nat.mod_mul_mod,
    Nat.mul_comm 256]

theorem initial (g : Forward.Guard s t) :
    Front t (header s) (serial s) (mark s) (count s) (seed s) := by
  refine ⟨g.entry.trans (if_pos (by unfold count; omega)).symm,
    ⟨g.mode,g.input,g.len,g.result,g.head,g.pad⟩,⟨g.lo,g.mid,g.high⟩,g.radix,g.limit,g.base,?_⟩
  exact g.current.trans (offset (serial s) (s.getByte 5166) 13).symm

theorem first_tag (s : MachineState) : tag (serial s) (digit s+12) = firstSerial s :=
  offset (serial s) (s.getByte 5166) 12

theorem first_query (s : MachineState) :
    query (header s) (firstSerial s) (seed s) = firstQuery s := by
  have w : words (header s) (firstSerial s) (seed s) = Forward.firstWords s := by
    funext i
    rcases i with _|_|_|_|_|_|_|_|i <;> rfl
  rw [query,w]
  rfl

theorem first_degree (s : MachineState) :
    radix (firstSerial s) (mark s) = firstRadix s := by
  simp only [radix,mark,Forward.special_iff,Forward.firstRadix]

theorem below_mark (ok : digit s ≤ 22) :
    (serial s).toNat + 256*(digit s+12) ≤ (mark s).toNat := by
  have h := serial_room s
  change _ ≤ (serial s + 8704#64).toNat
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem guard_chain (ok : digit s ≤ 22) (h : Hash) :
    extras (serial s) (mark s) (count s) = bonus s ∧
    chain h (header s) (serial s) (mark s) (count s) (seed s) = result h s := by
  have tail := before_limit (below_mark ok) h (header s)
    (decode (h (firstQuery s)) (firstRadix s))
  rw [show count s = (digit s+12)+1 from rfl,extras,chain,tail.1,Nat.add_zero,
    first_tag,edge,first_query,first_degree]
  refine ⟨?_,tail.2⟩
  simp only [extra,mark,Forward.special_iff,bonus]

end Alias29.U2752.Verifier.Unary
