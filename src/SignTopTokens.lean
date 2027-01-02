import SignStoreFrame
import Top2752Retained
import Alias29StartStrip

/-! After the selected subtrees have been copied, the 2,752 signer
splits each top child. Both calls use the image's 128/64 divider.
The token slots are in the order expected by the digest gate. -/

namespace Alias29.U2752.Signer.TopTokens
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.Images.FieldTree (Node nodeLo0 nodeLo1)
open Uniform2752.Digest (Mark Packet)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

/-- The two little-endian words at the start of a saved heap entry.
The third word of an internal entry holds child pointers. -/
def child (lo hi : Word) : Node := (hi ++ lo).setWidth 129

def pair (s : MachineState) : Node × Node :=
  (child (s.getMem 327744) (s.getMem 327752), child (s.getMem 327776) (s.getMem 327784))

theorem child_eq {x : Node} (fits : x.toNat < 2^128) : child (nodeLo0 x) (nodeLo1 x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [child, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (nodeLo0 x).isLt, Nat.shiftLeft_eq]
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The opposite child's token, indexed by the packet's HT3 leaf. -/
def mark (p : Node × Node) : Mark := fun x =>
  ⟨Top.markFor p x.1.2.2.2.val, Top.token_lt _⟩

structure Stored (t : MachineState) (p : Node × Node) : Prop where
  left : (t.getMem 4992).toNat = Top.token p.1
  right : (t.getMem 5000).toNat = Top.token p.2
  leftQuotient : (t.getMem 5008).toNat + (t.getMem 5016).toNat * 2^64 = Top.quotient p.1
  rightQuotient : (t.getMem 5024).toNat + (t.getMem 5032).toNat * 2^64 = Top.quotient p.2

variable {s t : MachineState} {p : Node × Node}

theorem Stored.bounds (h : Stored t p) :
    (t.getMem 4992).toNat < 75723 ∧ (t.getMem 5000).toNat < 75723 := by
  rw [h.left, h.right]
  exact ⟨Top.token_lt _, Top.token_lt _⟩

/-- The token premise of `Scan.TargetReady` and `Scan.ResumeData`. -/
theorem Stored.tokens (h : Stored t p) (x : Packet) :
    (t.getMem (if x.1.2.2.2.val < 256 then 5000 else 4992)).toNat = (mark p x).val := by
  simp only [mark, Top.markFor]
  split
  · exact h.right
  · exact h.left

/-- Only the two token slots of the protected region are needed to
transport the mark across table setup or a paid visit. -/
theorem Stored.tokens_of_keeps (h : Stored s p) (kept : Scan.Stores.Keeps s t) (x : Packet) :
    (t.getMem (if x.1.2.2.2.val < 256 then 5000 else 4992)).toNat = (mark p x).val := by
  rw [kept _ (by split <;> simp [Scan.Stores.Protected])]
  exact h.tokens x

/-- Identify the data from a selected pair when the children fit the
two copied words. No condition on either pointer word is needed. -/
theorem pair_eq (left : p.1.toNat < 2^128) (right : p.2.toNat < 2^128)
    (l₀ : s.getMem 327744 = nodeLo0 p.1) (l₁ : s.getMem 327752 = nodeLo1 p.1)
    (r₀ : s.getMem 327776 = nodeLo0 p.2) (r₁ : s.getMem 327784 = nodeLo1 p.2) :
    pair s = p := by
  rw [pair, l₀, l₁, r₀, r₁, child_eq left, child_eq right]

def clobber : List Reg := .x1 :: Startup.divmod128Clob

structure Exit (s t : MachineState) (p : Node × Node) : Prop where
  pc : t.pc = 0x10ec
  regs : RegsPreserved clobber s t
  frame : ∀ a : Word, a.toNat < 4992 ∨ 5040 ≤ a.toNat → t.getMem a = s.getMem a
  stored : Stored t p

theorem Exit.pair_preserved (h : Exit s t p) : pair t = pair s := by
  unfold pair
  rw [h.frame _ (by decide), h.frame _ (by decide), h.frame _ (by decide), h.frame _ (by decide)]

private def startCode : List (BitVec 32) :=
  [0x0401b503, 0x0481b583, 0x01355513, 0x02d59613, 0x00c56533, 0x0135d593,
   0x0005c637, 0x6f760613, 0x480000ef]

private def nextCode : List (BitVec 32) :=
  [0x00500313, 0x02665633, 0xaac13823, 0xaca13023, 0xacb13423,
   0x0601b503, 0x0681b583, 0x01355513, 0x02d59613, 0x00c56533, 0x0135d593,
   0x0005c637, 0x6f760613, 0x448000ef]

private def endCode : List (BitVec 32) :=
  [0x00500313, 0x02665633, 0xaac13c23, 0xaca13823, 0xacb13c23]

private theorem body_at : CodeAt image 0x107c (startCode ++ nextCode ++ endCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem divide_at : CodeAt image 0x151c Startup.CODE_divmod_128_64 :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev start.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x3) (.c 72#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r1 := (.c 0x10a0#64), r10 := (.bin .or (.bin .srl (.ld (.bin .add (.reg .x3) (.c 64#64))) (.c 19#64)) (.bin .sll e1 (.c 45#64))), r11 := (.bin .srl e1 (.c 19#64)), r12 := (.c 0x5c6f7#64) }, [], [.valid ⟨(some (.reg .x3)), 72#64⟩ 8, .valid ⟨(some (.reg .x3)), 64#64⟩ 8]⟩, (.c 0x151c#64), .jump, 9, 9⟩
theorem start : (symRun {} startCode 0x107c 9) = some start.res := by rfl
abbrev middle.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x3) (.c 104#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r1 := (.c 0x10d8#64), r6 := (.c 5#64), r10 := (.bin .or (.bin .srl (.ld (.bin .add (.reg .x3) (.c 96#64))) (.c 19#64)) (.bin .sll e1 (.c 45#64))), r11 := (.bin .srl e1 (.c 19#64)), r12 := (.c 0x5c6f7#64) }, [(⟨(some (.reg .x2)), 0xfffffffffffffac8#64⟩, (.reg .x11)), (⟨(some (.reg .x2)), 0xfffffffffffffac0#64⟩, (.reg .x10)), (⟨(some (.reg .x2)), 0xfffffffffffffab0#64⟩, (.bin .divu (.reg .x12) (.c 5#64)))], [.ne ⟨(some (.reg .x3)), 104#64⟩ ⟨(some (.reg .x2)), 0xfffffffffffffab0#64⟩, .ne ⟨(some (.reg .x3)), 104#64⟩ ⟨(some (.reg .x2)), 0xfffffffffffffac0#64⟩, .ne ⟨(some (.reg .x3)), 104#64⟩ ⟨(some (.reg .x2)), 0xfffffffffffffac8#64⟩, .valid ⟨(some (.reg .x3)), 104#64⟩ 8, .ne ⟨(some (.reg .x3)), 96#64⟩ ⟨(some (.reg .x2)), 0xfffffffffffffab0#64⟩, .ne ⟨(some (.reg .x3)), 96#64⟩ ⟨(some (.reg .x2)), 0xfffffffffffffac0#64⟩, .ne ⟨(some (.reg .x3)), 96#64⟩ ⟨(some (.reg .x2)), 0xfffffffffffffac8#64⟩, .valid ⟨(some (.reg .x3)), 96#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffffac8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffffac0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffffab0#64⟩ 8]⟩, (.c 0x151c#64), .jump, 14, 17⟩
theorem middle : (symRun { noAlias := true } nextCode 0x10a0 14) = some middle.res := by rfl
abbrev lastPart.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .divu (.reg .x12) (.c 5#64))
  ⟨⟨{ RegFile.init with r6 := (.c 5#64), r12 := e0 }, [(⟨(some (.reg .x2)), 0xfffffffffffffad8#64⟩, (.reg .x11)), (⟨(some (.reg .x2)), 0xfffffffffffffad0#64⟩, (.reg .x10)), (⟨(some (.reg .x2)), 0xfffffffffffffab8#64⟩, e0)], [.valid ⟨(some (.reg .x2)), 0xfffffffffffffad8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffffad0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xfffffffffffffab8#64⟩ 8]⟩, (.c 0x10ec#64), .fuel, 5, 8⟩
theorem lastPart : (symRun {} endCode 0x10d8 5) = some lastPart.res := by rfl

private theorem rejoin (n : Nat) (bound : n < 2^128) :
    n % 2^64 + (BitVec.ofNat 64 (n / 2^64)).toNat * 2^64 = n := by
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n / 2^64 < 2^64 by omega), Nat.mul_comm, Nat.mod_add_div]

private theorem shifted (lo hi : Word) :
    (lo >>> 19 ||| hi <<< 45).toNat + (hi >>> 19).toNat * 2^64 = Top.high (child lo hi) := by
  have h := Startup.shr19 (nd := hi ++ lo)
  unfold Startup.nodeLo0 Startup.nodeLo1 at h
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_eq_self,
    BitVec.extractLsb'_append_eq_of_le (by decide), BitVec.extractLsb'_eq_self] at h
  rw [h.1, h.2, BitVec.toNat_ofNat, Top.high, child, BitVec.toNat_setWidth_of_le (by decide)]
  exact rejoin _ (lt_of_le_of_lt (Nat.div_le_self ..) (hi ++ lo).isLt)

private theorem divide (pc : s.pc = 0x151c) (x : Node)
    (arg : (s.getReg .x10).toNat + (s.getReg .x11).toNat * 2^64 = Top.high x)
    (divisor : s.getReg .x12 = BitVec.ofNat 64 (5*75723)) :
    ∃ t k c, k ≤ 648 ∧ c ≤ 654 ∧ Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (rv64_divu (t.getReg .x12) 5).toNat = Top.token x ∧
      (t.getReg .x10).toNat + (t.getReg .x11).toNat * 2^64 = Top.quotient x ∧
      RegsPreserved clobber s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t,k,c,hk,hc,steps,ret,q0,q1,rem,regs,mem⟩ :=
    Startup.divmod128_64_spec divide_at s pc _ _ (5*75723) (by decide) (by decide) rfl rfl divisor
  rw [arg] at q0 q1 rem
  refine ⟨t,k,c,hk,hc,steps,ret,?_,?_,regs.mono (by decide),mem⟩
  · rw [rem, rv64_divu_toNat _ _ (by decide), BitVec.toNat_ofNat]
    change Top.high x % (5*75723) % 2^64 / 5 = Top.high x / 5 % 75723
    rw [Nat.mod_eq_of_lt (show Top.high x % (5*75723) < 2^64 from
      (Nat.mod_lt _ (by decide)).trans (by decide)), Nat.mod_mul_right_div_self]
  · rw [q0, q1, BitVec.toNat_ofNat, Nat.mod_mod]
    apply rejoin
    exact lt_of_le_of_lt (Nat.div_le_self ..)
      (Nat.div_lt_of_lt_mul (x.isLt.trans_le (by decide)))

private theorem stores_left (state : s.getReg .x2 = 0x18d0) (a : Word) :
    (middle.res.toState s).getMem a =
      if a = 5016 then s.getReg .x11 else if a = 5008 then s.getReg .x10 else
      if a = 4992 then rv64_divu (s.getReg .x12) 5 else s.getMem a := by
  change (if a = s.getReg .x2 + (-1336#64) then s.getReg .x11 else
    if a = s.getReg .x2 + (-1344#64) then s.getReg .x10 else
    if a = s.getReg .x2 + (-1360#64) then rv64_divu (s.getReg .x12) 5 else s.getMem a) = _
  rw [state]
  rfl

private theorem stores_right (state : s.getReg .x2 = 0x18d0) (a : Word) :
    (lastPart.res.toState s).getMem a =
      if a = 5032 then s.getReg .x11 else if a = 5024 then s.getReg .x10 else
      if a = 5000 then rv64_divu (s.getReg .x12) 5 else s.getMem a := by
  change (if a = s.getReg .x2 + (-1320#64) then s.getReg .x11 else
    if a = s.getReg .x2 + (-1328#64) then s.getReg .x10 else
    if a = s.getReg .x2 + (-1352#64) then rv64_divu (s.getReg .x12) 5 else s.getMem a) = _
  rw [state]
  rfl

/-- The entire token block through both returns and all six stores.
It needs no hypothesis on the saved child values or other memory. -/
theorem run (pc : s.pc = 0x107c) (state : s.getReg .x2 = 0x18d0) (heap : s.getReg .x3 = 0x50000) :
    ∃ t k c, k ≤ 1324 ∧ c ≤ 1342 ∧ Steps image s k c t ∧ Exit s t (pair s) := by
  let u := start.res.toState s
  have beginRun : Steps image s 9 9 u :=
    symRun_sound start (CodeAt.sub body_at 0 9 (by decide)) s pc (by
      simp only [Result.obligs, start.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, heap]
      decide)
  have beginRegs : RegsPreserved clobber s u := SymState.regsPreserved rfl _ _
  have leftArg : (u.getReg .x10).toNat + (u.getReg .x11).toNat * 2^64 = Top.high (pair s).1 := by
    change (s.getMem (s.getReg .x3 + 64) >>> 19 ||| s.getMem (s.getReg .x3 + 72) <<< 45).toNat +
      (s.getMem (s.getReg .x3 + 72) >>> 19).toNat * 2^64 = _
    rw [heap]
    exact shifted _ _
  obtain ⟨v,k₁,c₁,hk₁,hc₁,leftRun,ret₁,token₁,quot₁,regs₁,mem₁⟩ :=
    divide (s := u) rfl _ leftArg rfl
  have pc₁ : v.pc = 0x10a0 := ret₁.trans (by change 0x10a0#64 &&& ~~~1#64 = _; decide)
  have state₁ : v.getReg .x2 = 0x18d0 := (regs₁ _ (by decide)).trans state
  have heap₁ : v.getReg .x3 = 0x50000 := (regs₁ _ (by decide)).trans heap
  replace mem₁ : ∀ a, v.getMem a = s.getMem a := mem₁
  let w := middle.res.toState v
  have nextRun : Steps image v 14 17 w :=
    symRun_sound middle (CodeAt.sub body_at 9 14 (by decide)) v pc₁ (by
      simp only [Result.obligs, middle.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, state₁, heap₁]
      decide)
  have nextRegs : RegsPreserved clobber v w := SymState.regsPreserved rfl _ _
  have rightArg : (w.getReg .x10).toNat + (w.getReg .x11).toNat * 2^64 = Top.high (pair s).2 := by
    change (v.getMem (v.getReg .x3 + 96) >>> 19 ||| v.getMem (v.getReg .x3 + 104) <<< 45).toNat +
      (v.getMem (v.getReg .x3 + 104) >>> 19).toNat * 2^64 = _
    rw [heap₁, mem₁, mem₁]
    exact shifted _ _
  obtain ⟨z,k₂,c₂,hk₂,hc₂,rightRun,ret₂,token₂,quot₂,regs₂,mem₂⟩ :=
    divide (s := w) rfl _ rightArg rfl
  have pc₂ : z.pc = 0x10d8 := ret₂.trans (by change 0x10d8#64 &&& ~~~1#64 = _; decide)
  have state₂ : z.getReg .x2 = 0x18d0 := (regs₂ _ (by decide)).trans state₁
  have endRun : Steps image z 5 8 (lastPart.res.toState z) :=
    symRun_sound lastPart (CodeAt.sub body_at 23 5 (by decide)) z pc₂ (by
      simp only [Result.obligs, lastPart.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, state₂]
      decide)
  have endRegs : RegsPreserved clobber z (lastPart.res.toState z) := SymState.regsPreserved rfl _ _
  refine ⟨_,_,_,?_,?_,((((beginRun.trans leftRun).trans nextRun).trans rightRun).trans endRun),
    rfl,?_,?_,?_⟩
  · omega
  · omega
  · intro r hr
    rw [endRegs r hr,regs₂ r hr,nextRegs r hr,regs₁ r hr,beginRegs r hr]
  · intro a ha
    rw [stores_right state₂, if_neg (by rintro rfl; revert ha; decide),
      if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), mem₂]
    unfold w
    rw [stores_left state₁, if_neg (by rintro rfl; revert ha; decide),
      if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), mem₁]
  · have prev (a : Word) := (mem₂ a).trans (stores_left state₁ a)
    constructor <;> simp only [stores_right state₂, BitVec.reduceEq, ↓reduceIte, prev]
    exacts [token₁, token₂, quot₁, quot₂]

#print axioms divide_at
#print axioms pair_eq
#print axioms run
#print axioms Exit.pair_preserved
#print axioms Stored.bounds
#print axioms Stored.tokens
#print axioms Stored.tokens_of_keeps
end Alias29.U2752.Signer.TopTokens
