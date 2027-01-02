import VerifierGuardLanes
import VerifierRing2752

/-! The initial guard chain through PC 7040. Both entry points use the
same first request and give the same pure chain expression. -/
namespace Alias29.U2752.Verifier.Unary
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run atPart)
open OracleComp
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 750000

open Forward (header serial firstQuery firstRadix)
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
attribute [local irreducible] Forward.item serial

variable {s t u v : MachineState}

private theorem digit_bound (x : Alphabet.Symbols) : RingDigits.digit x 46 ≤ 22 :=
  (Alphabet.guardOK _ x.2.2.2.2.2.2.2.2.2.2.2.isLt).2.2.1

/-- The earlier ring-digit stores supply the range. Only the word at
5160 needs transporting through the signature unpacker. -/
theorem valid_digit {a : Uniform2752.Digest.Accepted} (p : RingDigits.AtUnpack t u a)
    (same : s.getMem 5160 = u.getMem 5160) : digit s ≤ 22 := by
  have e : s.getByte 5166 = u.getByte 5166 := by
    change extractByte (s.getMem 5160) 6 = _
    rw [same]; rfl
  rw [digit,e]
  exact (p.byte 46 (by decide)).trans_le (digit_bound _)

/-- Recover the two persistent packet words as well as all six writes
from the first call's existing query equality. -/
theorem packet_words (g : Forward.Guard s t) (c : Forward.Call s t u)
    (j : Nat) (hj : j < 8) :
    u.getMem (4096 + BitVec.ofNat 64 (8*j)) = Forward.firstWords s j := by
  let w := fun i => u.getMem (4096 + BitVec.ofNat 64 (8*i))
  have eq := hashInput_eq_mkQuery u 4096 1 le_rfl w
    ((c.regs _ (by decide)).trans g.input) ((c.regs _ (by decide)).trans g.len)
    (by decide) (by decide) (fun _ _ => rfl)
  have same : mkQuery 1 le_rfl w = mkQuery 1 le_rfl (Forward.firstWords s) := eq.symm.trans c.query
  exact ((query_word 1 le_rfl w hj).symm.trans
    (congrArg (fun q : Query => unpackWord q.2 j) same)).trans
      (query_word 1 le_rfl (Forward.firstWords s) hj)

theorem first_call (g : Forward.Guard s t) (c : Forward.Call s t u) :
    Call u (header s) (tag (serial s) (digit s+12)) (mark s) (seed s) := by
  rw [first_tag]
  refine ⟨c.pc,c.op,⟨c.mode,(c.regs _ (by decide)).trans g.input,
    (c.regs _ (by decide)).trans g.len,(c.regs _ (by decide)).trans g.result,
    packet_words g c 0 (by decide),packet_words g c 2 (by decide)⟩,c.tag,?_,?_⟩
  · rw [first_degree,c.radix]
  · rw [first_query,c.query]

abbrev Done (h : Hash) (s v : MachineState) : Prop :=
  Front v (header s) (serial s) (mark s) 0 (result h s)

theorem Done.pc {h : Hash} (d : Done h s v) : v.pc = 7040 :=
  Front.pc d |>.trans (if_neg (by decide))

/-- Continue from the reply to the first call. The first HASH has
already been paid. The remaining calls all use radix 131. -/
theorem from_reply (g : Forward.Guard s t) (c : Forward.Call s t u)
    (ok : digit s ≤ 22) (h : Hash) :
    let n := digit s + 12
    ∃ v, Run h (writeHash u (h (firstQuery s))) v (11+27*n) (14+29*n) n ∧
      Done h s v ∧ Keep u v := by
  have bound := below_mark ok
  obtain ⟨w,step,front,k⟩ := (first_call g c).reply
    ((c.regs _ (by decide)).trans g.base) ((c.regs _ (by decide)).trans g.limit)
    (Nat.lt_of_le_of_lt bound (mark s).isLt) (h (firstQuery s))
  rw [first_tag,first_degree] at front
  obtain ⟨v,r,f,l⟩ := front.below bound h
  have path := (Run.steps h step).trans r
  rw [Nat.zero_add] at path
  exact ⟨v,path,f,k.trans l⟩

/-- The whole guard pass. Its ordinary cost is 29 cycles per call plus
one for the initial radix change when the digit is 22. -/
theorem guard (g : Forward.Guard s t) (ok : digit s ≤ 22) (h : Hash) :
    ∃ v, Run h t v (27*count s+bonus s) (29*count s+bonus s) (count s) ∧
      Done h s v ∧ Keep t v := by
  have fit : (serial s).toNat + 256*count s < 2^64 := by
    have := serial_room s
    unfold count
    omega
  obtain ⟨v,p,f,k⟩ := (initial g).loop fit h
  obtain ⟨d,x⟩ := guard_chain ok h
  rw [d] at p
  rw [x] at f
  exact ⟨v,p,f,k⟩

theorem saved (g : Forward.Guard s t) (k : Keep t v) (i : Nat) (hi : i < 46) :
    v.getMem (Forward.slot i) = Forward.item s i := by
  rw [k.mem _ (.inr (.inr (.inr (by rw [Forward.slot_nat hi]; omega)))),g.saved i hi]

theorem outside (g : Forward.Guard s t) (k : Keep t v)
    (p : Word) (hp : p.toNat < 4096 ∨ 4192 ≤ p.toNat)
    (rows : p.toNat < 5184 ∨ 5552 ≤ p.toNat) : v.getMem p = s.getMem p := by
  have safe : Safe p := hp.imp_right fun high => .inr (.inr high)
  rw [k.mem p safe]
  apply g.frame.away le_rfl p _ _ rows <;> rintro rfl <;> exact absurd hp (by decide)

/-- Include the 46 forward records from successful unpack. -/
theorem from_ring (hp : s.pc = 6496) (ok : digit s ≤ 22) (h : Hash) :
    ∃ t v k, Forward.Guard s t ∧ Done h s v ∧ Keep t v ∧ 918 ≤ k ∧ k ≤ 1010 ∧
      Run h s v (k+(27*count s+bonus s)) (k+(29*count s+bonus s)) (count s) := by
  obtain ⟨t,k,p,lo,hi,g⟩ := Forward.to_guard hp
  obtain ⟨v,path,f,m⟩ := guard g ok h
  have run := (Run.steps h p).trans path
  rw [Nat.zero_add] at run
  exact ⟨t,v,k,g,f,m,lo,hi,run⟩

end Alias29.U2752.Verifier.Unary
