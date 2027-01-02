import Images2752
import Alias29DpMath
import Alias29TreePoly
import Uniform2752Unrank

/-! Shared signer half decoding from the stored count table. The branch at
0x20c0 scans blocks of suffixes in their natural digit order. -/

namespace Alias29.U2752.Signer.HalfDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Dp
open Uniform2752.Rank (ways half seek seek_spec ways_eq by_digit)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev program := legacy2752.image .sign
def code := Alias29.Images.unpack 32 15 Alias29.Images.Sections.CODE_unrank_half

theorem placed : CodeAt program 0x20b0 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private def startCode := code.take 1
private def downCode := (code.drop 1).take 2
private def testCode := (code.drop 3).take 2
private def skipCode := (code.drop 5).take 3
private def emitCode := (code.drop 8).take 6

abbrev start.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x2000#64) }, [], []⟩, (.c 0x20b4#64), .fuel, 1, 1⟩
theorem start : (symRun {} startCode 0x20b0 1) = some start.res := by rfl
abbrev down.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sub (.reg .x11) (.reg .x7))
  ⟨⟨{ RegFile.init with r11 := e0, r28 := e0 }, [], []⟩, (.c 0x20bc#64), .fuel, 2, 2⟩
theorem down : (symRun {} downCode 0x20b4 2) = some down.res := by rfl
abbrev test.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x11))
  ⟨⟨{ RegFile.init with r5 := e0 }, [], [.valid ⟨(some (.reg .x11)), 0#64⟩ 8]⟩, (.ite .ltu (.reg .x10) e0 (.c 0x20d0#64) (.c 0x20c4#64)), .branch, 2, 2⟩
theorem test : (symRun {} testCode 0x20bc 2) = some test.res := by rfl
abbrev skipPart.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.bin .sub (.reg .x10) (.reg .x5)), r11 := (.bin .add (.reg .x11) (.c 0xfffffffffffffff8#64)) }, [], []⟩, (.c 0x20bc#64), .jump, 3, 3⟩
theorem skipPart : (symRun {} skipCode 0x20c4 3) = some skipPart.res := by rfl
abbrev emit.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sub (.reg .x28) (.reg .x11))
  let e1 : E := (.bin .srl e0 (.c 3#64))
  let e2 : E := (.bin .add (.reg .x14) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r6 := e1, r13 := (.bin .add (.reg .x13) (.c 8#64)), r14 := e2 }, [(⟨(some (.reg .x13)), 0#64⟩, e1)], [.valid ⟨(some (.reg .x13)), 0#64⟩ 8]⟩, (.ite .ne e2 (.c 0#64) (.c 0x20b4#64) (.c 0x20e8#64)), .branch, 6, 6⟩
theorem emit : (symRun {} emitCode 0x20d0 6) = some emit.res := by rfl

def clobber : List Reg := [.x5,.x6,.x10,.x11,.x13,.x14,.x28]
def loop (k : Nat) : Word := if k = 0 then 0x20e8 else 0x20b4

end Alias29.U2752.Signer.HalfDecode

namespace Alias29.U2752.Signer.HalfUpper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Dp
open Uniform2752.Rank (ways half seek seek_spec ways_eq by_digit)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open HalfDecode (program placed start down test skipPart emit clobber loop)

def ptr (base n j : Nat) := BitVec.ofNat 64 (base + 512 + n*8192 + j*8)
def count (width n j : Nat) := ways (fun _ : Fin n => width) j
def limit (base : Nat) := if base = 0x10000 then 397 else 435

def Table (base width : Nat) (s : MachineState) : Prop :=
  ∀ k : Nat, k ≤ 11 → ∀ j : Nat, j ≤ limit base → (s.getMem (ptr base k j)).toNat = count width k j


def block (width k sum d : Nat) := if d ≤ sum then count width k (sum-d) else 0

variable {base width : Nat} {s t : MachineState} {n k sum rank out : Nat}

theorem Table.keep (h : Table base width s) (same : ∀ a, t.getMem a = s.getMem a) :
    Table base width t := fun k hk j hj => by rw [same]; exact h k hk j hj

private theorem limit_le (base : Nat) : limit base ≤ 435 := by
  unfold limit
  split <;> decide

private theorem tail_eq {ws : Fin (k+1) → Nat} (tail : ∀ i, 0 < i.val → ws i = width) :
    Fin.tail ws = fun _ => width := by
  funext i
  exact tail i.succ (Nat.succ_pos _)

private theorem blocks {ws : Fin (k+1) → Nat} (tail : ∀ i, 0 < i.val → ws i = width) :
    Uniform2752.Rank.digitBlock ws sum = block width k sum := by
  funext d
  rw [Uniform2752.Rank.digitBlock,tail_eq tail]
  rfl

private theorem check_block {im : Image} (site : CodeAt im 0x20b0 HalfDecode.code)
    (hb : base = 0x10000 ∨ base = 0x28000) (hn : n ≤ 11) (hs : sum ≤ limit base) (h : Table base width s)
    (pc : s.pc = 0x20bc) (small : rank < 2^64)
    (r : s.getReg .x10 = BitVec.ofNat 64 rank) (p : s.getReg .x11 = ptr base n sum) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if rank < block width n sum 0 then 0x20d0 else 0x20c4) ∧
      t.getReg .x5 = BitVec.ofNat 64 (block width n sum 0) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have cap := hs.trans (limit_le base)
  have valid : accessValid (s.getReg .x11) 8 = true := by
    rw [p,ptr]
    exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
  have q := symRun_sound test (CodeAt.sub site 3 2 (by decide)) s pc (by
    simpa [Result.obligs,test.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using valid)
  have val : (s.getMem (s.getReg .x11)).toNat = block width n sum 0 := by
    rw [p, h n hn sum hs, block, if_pos (Nat.zero_le _), Nat.sub_zero]
  refine ⟨_,q,?_,?_,SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  · change (if (s.getReg .x10).ult (s.getMem (s.getReg .x11)) then
      (0x20d0 : Word) else 0x20c4) = _
    simp only [BitVec.ult,r,bv_ofNat_toNat_of_lt small,val,decide_eq_true_eq]
  · change s.getMem (s.getReg .x11) = _
    rw [← val,BitVec.ofNat_toNat]
    rfl

private theorem skip_block {im : Image} (site : CodeAt im 0x20b0 HalfDecode.code)
    (hb : base = 0x10000 ∨ base = 0x28000) (hn : n ≤ 11) (hs : sum ≤ limit base) (pos : 0 < sum)
    (pc : s.pc = 0x20c4) (small : rank < 2^64)
    (r : s.getReg .x10 = BitVec.ofNat 64 rank) (p : s.getReg .x11 = ptr base n sum)
    (v : s.getReg .x5 = BitVec.ofNat 64 (block width n sum 0)) (le : block width n sum 0 ≤ rank) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x20bc ∧
      t.getReg .x10 = BitVec.ofNat 64 (rank - block width n sum 0) ∧
      t.getReg .x11 = ptr base n (sum-1) ∧
      RegsPreserved [.x10,.x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have cap := hs.trans (limit_le base)
  have q := symRun_sound skipPart (CodeAt.sub site 5 3 (by decide)) s pc True.intro
  refine ⟨_,q,rfl,?_,?_,SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  · change s.getReg .x10 - s.getReg .x5 = _
    rw [r,v,bv_ofNat_sub le small]
  · change s.getReg .x11 + 18446744073709551608#64 = _
    rw [sub_imm _ (BitVec.ofNat 64 8) 18446744073709551608#64 (by decide),p,ptr,ptr,bv_ofNat_sub (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)

private theorem scan {im : Image} (site : CodeAt im 0x20b0 HalfDecode.code)
    (hb : base = 0x10000 ∨ base = 0x28000) (fuel : Nat) (hn : n ≤ 11) (hs : sum ≤ limit base) (h : Table base width s)
    (pc : s.pc = 0x20bc) (small : rank < 2^64)
    (valid : rank < ∑ i ∈ Finset.range fuel, block width n sum i)
    (r : s.getReg .x10 = BitVec.ofNat 64 rank) (p : s.getReg .x11 = ptr base n sum) :
    let x := seek (block width n sum) fuel rank
    ∃ t, Steps im s (5*x.1+2) (5*x.1+2) t ∧ t.pc = 0x20d0 ∧
      t.getReg .x10 = BitVec.ofNat 64 x.2 ∧ t.getReg .x11 = ptr base n (sum-x.1) ∧
      RegsPreserved [.x5,.x10,.x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  induction fuel generalizing s sum rank with
  | zero => simp at valid
  | succ f ih =>
    obtain ⟨u,ru,pcu,v,gu,mu⟩ := check_block site hb hn hs h pc small r p
    by_cases lt : rank < block width n sum 0
    · rw [if_pos lt] at pcu
      simp only [seek,if_pos lt,Nat.sub_zero]
      exact ⟨u,ru,pcu,(gu _ (by decide)).trans r,(gu _ (by decide)).trans p,gu.mono (by decide),mu⟩
    · rw [if_neg lt] at pcu
      rw [Finset.sum_range_succ'] at valid
      have pos : 0 < sum := by
        by_contra z
        have eq : sum = 0 := by omega
        subst sum
        simp [block] at valid lt
        omega
      have shift : (fun i => block width n sum (i+1)) = block width n (sum-1) := by
        funext i
        rw [block,block,show sum-(i+1) = sum-1-i by omega]
        split_ifs <;> first | rfl | omega
      have sub : rank - block width n sum 0 < ∑ i ∈ Finset.range f, block width n (sum-1) i := by
        rw [← shift]
        dsimp only
        omega
      obtain ⟨w,rw',pcw,rw10,rw11,gw,mw⟩ := skip_block site hb hn hs pos pcu small
        ((gu _ (by decide)).trans r) ((gu _ (by decide)).trans p) v (by omega)
      obtain ⟨t,rt,pct,rt10,rt11,gt,mt⟩ := ih (s := w) (by omega)
        ((h.keep mu).keep mw) pcw (by omega) sub rw10 rw11
      simp only [seek, if_neg lt, shift]
      refine ⟨t, ((ru.trans rw').trans rt).of_eq (by omega) (by omega),pct,rt10,?_,
        (gu.trans gw (c := [.x5,.x10,.x11]) (by decide) (by decide)).trans gt
          (by decide) (by decide),fun a => (mt a).trans ((mw a).trans (mu a))⟩
      rw [rt11]
      congr 1
      omega

private theorem jump {counter : Word} (hk : k < 11) (h : counter = BitVec.ofNat 64 k) :
    (if counter != 0#64 then (0x20b4 : Word) else 0x20e8) = loop k := by
  by_cases z : k = 0
  · subst k
    subst counter
    rfl
  · have nz : counter ≠ 0#64 := by rw [h]; exact ofNat_ne (b := 0) (by omega) (by omega) z
    rw [if_pos (bne_iff_ne.mpr nz),loop,if_neg z]

private theorem one {im : Image} (site : CodeAt im 0x20b0 HalfDecode.code)
    (hb : base = 0x10000 ∨ base = 0x28000) (first : Nat)
    (hk : k < 11) (hs : sum ≤ limit base) (h : Table base width s)
    (valid : rank < ∑ i ∈ Finset.range first, block width k sum i) (small : rank < 2^64)
    (high : out+8 ≤ 0x420b0)
    (aligned : out % 8 = 0) (pc : s.pc = 0x20b4) (stride : s.getReg .x7 = 8192)
    (r : s.getReg .x10 = BitVec.ofNat 64 rank) (p : s.getReg .x11 = ptr base (k+1) sum)
    (dst : s.getReg .x13 = BitVec.ofNat 64 out) (len : s.getReg .x14 = BitVec.ofNat 64 (k+1)) :
    let x := seek (block width k sum) first rank
    x.1 ≤ sum ∧ x.2 < count width k (sum-x.1) ∧
    ∃ t, Steps im s (10+5*x.1) (10+5*x.1) t ∧ t.pc = loop k ∧
      t.getReg .x10 = BitVec.ofNat 64 x.2 ∧ t.getReg .x11 = ptr base k (sum-x.1) ∧
      t.getReg .x13 = BitVec.ofNat 64 (out+8) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧
      RegsPreserved clobber s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 out then BitVec.ofNat 64 x.1 else s.getMem a := by
  intro x
  have cap := hs.trans (limit_le base)
  obtain ⟨_,suffix,_⟩ := seek_spec _ _ _ valid
  change x.2 < block width k sum x.1 at suffix
  have le : x.1 ≤ sum := by
    by_contra h
    simp [block,h] at suffix
  rw [block,if_pos le] at suffix
  have step := symRun_sound down (CodeAt.sub site 1 2 (by decide)) s pc True.intro
  let u := down.res.toState s
  have gu : RegsPreserved [.x11,.x28] s u := SymState.regsPreserved rfl _ _
  have mu : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have col : u.getReg .x11 = ptr base k sum := by
    change s.getReg .x11 - s.getReg .x7 = _
    rw [p,stride,ptr,ptr,show (8192:Word) = BitVec.ofNat 64 8192 from rfl,
      bv_ofNat_sub (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have initial : u.getReg .x28 = ptr base k sum := col
  obtain ⟨w,walk,pcw,rw10,rw11,gw,mw⟩ := scan site hb first (by omega) hs (h.keep mu) rfl small
    valid ((gu _ (by decide)).trans r) col
  have dest : w.getReg .x13 = BitVec.ofNat 64 out :=
    (gw _ (by decide)).trans ((gu _ (by decide)).trans dst)
  have rem : w.getReg .x14 = BitVec.ofNat 64 (k+1) :=
    (gw _ (by decide)).trans ((gu _ (by decide)).trans len)
  have ok : accessValid (w.getReg .x13) 8 = true := by
    rw [dest]
    exact valid8 aligned (by unfold MEMORY_BYTES; omega)
  change Steps im u (5*x.1+2) (5*x.1+2) w at walk
  change w.getReg .x11 = ptr base k (sum-x.1) at rw11
  have store := symRun_sound emit (CodeAt.sub site 8 6 (by decide)) w pcw (by
    simpa [Result.obligs,emit.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using ok)
  have dec : w.getReg .x14 + 18446744073709551615#64 = BitVec.ofNat 64 k := by
    rw [sub_imm _ (BitVec.ofNat 64 1) 18446744073709551615#64 (by decide),rem,bv_ofNat_sub (by omega) (by omega),
      Nat.add_sub_cancel]
  have reg : RegsPreserved [.x6,.x13,.x14] w (emit.res.toState w) :=
    SymState.regsPreserved rfl _ _
  refine ⟨le,suffix,_,((step.trans walk).trans store).of_eq (by change 2+_+6 = _; omega) (by change 2+_+6 = _; omega),?_,
    (reg _ (by decide)).trans rw10,(reg _ (by decide)).trans rw11,?_,dec,
    (gu.trans gw (c := clobber) (by decide) (by decide)).trans reg (by decide) (by decide),?_⟩
  · simp only [Result.toState_pc,emit.res,E.eval,CmpOp.eval,BinOp.eval]
    exact jump hk dec
  · change w.getReg .x13 + 8#64 = _
    rw [dest]
    exact ofNat_add out 8
  · intro a
    simp only [Result.toState_getMem,emit.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    change (if a = w.getReg .x13 then (w.getReg .x28 - w.getReg .x11) >>> 3 else w.getMem a) = _
    rw [dest, mw, mu, gw .x28 (by decide), initial, rw11]
    split
    case isFalse => rfl
    rw [ptr,ptr,bv_ofNat_sub (by omega) (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega

private theorem digits {im : Image} (site : CodeAt im 0x20b0 HalfDecode.code)
    (hb : base = 0x10000 ∨ base = 0x28000) (n : Nat)
    (ws : Fin n → Nat) (tail : ∀ i : Fin n, 0 < i.val → ws i = width)
    (hn : n ≤ 11) (hs : sum ≤ limit base) (h : Table base width s)
    (valid : rank < ways ws sum) (small : rank < 2^64)
    (low : 0x42000 ≤ out) (high : out+8*n ≤ 0x420b0)
    (aligned : out % 8 = 0) (pc : s.pc = loop n) (stride : s.getReg .x7 = 8192)
    (r : s.getReg .x10 = BitVec.ofNat 64 rank) (p : s.getReg .x11 = ptr base n sum)
    (dst : s.getReg .x13 = BitVec.ofNat 64 out) (len : s.getReg .x14 = BitVec.ofNat 64 n) :
    ∃ t, Steps im s (10*n+5*sum) (10*n+5*sum) t ∧ t.pc = 0x20e8 ∧
      t.getReg .x13 = BitVec.ofNat 64 (out+8*n) ∧ t.getReg .x14 = 0 ∧
      RegsPreserved clobber s t ∧
      (∀ a : Word, a.toNat < out ∨ out+8*n ≤ a.toNat → t.getMem a = s.getMem a) ∧
      ∀ i : Fin n, (t.getMem (BitVec.ofNat 64 (out+i.val*8))).toNat =
        half ws sum rank i := by
  induction n generalizing s sum rank out with
  | zero =>
    rw [ways_eq] at valid
    obtain ⟨d,hd⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt valid)
    have z := (Uniform2752.Rank.mem_words.mp hd).2
    have e : sum = 0 := by simpa using z.symm
    subst sum
    exact ⟨s,.refl _,pc,dst,len,.refl _ _,fun _ _ => rfl,fun i => Fin.elim0 i⟩
  | succ k ih =>
    have cap := limit_le base
    rw [ways_eq,by_digit,blocks tail] at valid
    let x := seek (block width k sum) (ws 0) rank
    obtain ⟨le,suffix,u,steps,pcu,u10,u11,u13,u14,gu,mu⟩ :=
      one site hb (ws 0) hn hs h valid small (by omega) aligned pc stride r p dst len
    have table : Table base width u := by
      intro i hi j hj
      rw [mu,if_neg]
      · exact h i hi j hj
      · exact ofNat_ne (by omega) (by omega) (by omega)
    have fit : x.2 < 2^64 := by
      rw [← table k (by omega) (sum-x.1) (by omega)] at suffix
      exact suffix.trans (BitVec.isLt _)
    obtain ⟨t,run,pct,t13,t14,gt,mt,cs⟩ := ih (s := u) (sum := sum-x.1) (rank := x.2)
      (out := out+8) (fun _ => width) (fun _ _ => rfl) (by omega) (by omega) table suffix fit (by omega) (by omega) (by omega) pcu
      ((gu _ (by decide)).trans stride) u10 u11 u13 u14
    dsimp only [x] at run
    refine ⟨t,(steps.trans run).of_eq (by omega) (by omega),pct,
      t13.trans (by congr 1; omega), t14, gu.trans gt (fun _ e => e) (fun _ e => e),?_,?_⟩
    · intro a ha
      rw [mt _ (by omega),mu,if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at ha
      omega
    · intro i
      rw [half,blocks tail,tail_eq tail]
      change _ = Fin.cons (α := fun _ => Nat) x.1
        (half (fun _ : Fin k => width) (sum-x.1) x.2) i
      cases i using Fin.cases with
      | zero =>
        change (t.getMem (BitVec.ofNat 64 out)).toNat = x.1
        rw [mt _ (by rw [bv_ofNat_toNat_of_lt (by omega)];omega),mu,if_pos rfl,
          bv_ofNat_toNat_of_lt (by omega)]
      | succ i =>
        rw [Fin.cons_succ,Fin.val_succ,show out + (i.val+1)*8 = out+8+i.val*8 by omega]
        exact cs i

/-- Shared call on a valid rank. Both instructions and cycles equal the
linear bound, including initialization and return. -/
theorem run_at {im : Image} (site : CodeAt im 0x20b0 HalfDecode.code)
    (base width : Nat) (hb : base = 0x10000 ∨ base = 0x28000)
    (s : MachineState) (n sum rank out : Nat) (ws : Fin n → Nat)
    (tail : ∀ i : Fin n, 0 < i.val → ws i = width)
    (hn : n ≤ 11) (pos : 0 < n) (hs : sum ≤ limit base) (valid : rank < ways ws sum) (small : rank < 2^64)
    (low : 0x42000 ≤ out) (high : out+8*n ≤ 0x420b0) (aligned : out % 8 = 0)
    (h : Table base width s) (pc : s.pc = 0x20b0)
    (r : s.getReg .x10 = BitVec.ofNat 64 rank) (p : s.getReg .x11 = ptr base n sum)
    (dst : s.getReg .x13 = BitVec.ofNat 64 out) (len : s.getReg .x14 = BitVec.ofNat 64 n)
    (ret : (s.getReg .x1).toNat % 2 = 0) :
    ∃ t, Steps im s (10*n+5*sum+2) (10*n+5*sum+2) t ∧ t.pc = s.getReg .x1 ∧
      t.getReg .x13 = BitVec.ofNat 64 (out+8*n) ∧ t.getReg .x14 = 0 ∧
      (∀ i : Fin n, (t.getMem (BitVec.ofNat 64 (out+i.val*8))).toNat =
        half ws sum rank i) ∧
      (∀ a : Word, a.toNat < out ∨ out+8*n ≤ a.toNat → t.getMem a = s.getMem a) ∧
      (∀ r : Reg, r ∈ [.x1,.x2,.x9,.x19,.x31] → t.getReg r = s.getReg r) := by
  have entry := symRun_sound start (CodeAt.sub site 0 1 (by decide)) s pc True.intro
  let u := start.res.toState s
  have gu : RegsPreserved [.x7] s u := SymState.regsPreserved rfl _ _
  have first : u.pc = loop n := by rw [loop,if_neg pos.ne']; rfl
  obtain ⟨t,walk,pct,t13,t14,gt,mt,cs⟩ := digits site hb n ws tail hn hs (s := u) h valid small low high aligned first
    rfl ((gu _ (by decide)).trans r) ((gu _ (by decide)).trans p)
    ((gu _ (by decide)).trans dst) ((gu _ (by decide)).trans len)
  have back := Steps.of_ret site 14 rfl t pct
  have g := gu.trans gt (c := .x7 :: clobber) (by decide) (by decide)
  refine ⟨_,((entry.trans walk).trans back).of_eq (by change 1+_+1 = _; omega)
    (by change 1+_+1 = _; omega),?_,MachineState.getReg_setPC.trans t13,
    MachineState.getReg_setPC.trans t14,cs,mt,?_⟩
  · change t.getReg .x1 &&& ~~~1#64 = _
    rw [g _ (by decide),Alias29.Images.FieldTree.bv_and_not_one_of_even ret]
  · intro a ha
    rw [MachineState.getReg_setPC]
    apply g
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> decide

/-- Shared call on a valid rank. Both instructions and cycles equal the
linear bound, including initialization and return. -/
theorem run (base width : Nat) (hb : base = 0x10000 ∨ base = 0x28000)
    (s : MachineState) (n sum rank out : Nat) (ws : Fin n → Nat)
    (tail : ∀ i : Fin n, 0 < i.val → ws i = width)
    (hn : n ≤ 11) (pos : 0 < n) (hs : sum ≤ limit base) (valid : rank < ways ws sum) (small : rank < 2^64)
    (low : 0x42000 ≤ out) (high : out+8*n ≤ 0x420b0) (aligned : out % 8 = 0)
    (h : Table base width s) (pc : s.pc = 0x20b0)
    (r : s.getReg .x10 = BitVec.ofNat 64 rank) (p : s.getReg .x11 = ptr base n sum)
    (dst : s.getReg .x13 = BitVec.ofNat 64 out) (len : s.getReg .x14 = BitVec.ofNat 64 n)
    (ret : (s.getReg .x1).toNat % 2 = 0) :
    ∃ t, Steps program s (10*n+5*sum+2) (10*n+5*sum+2) t ∧ t.pc = s.getReg .x1 ∧
      t.getReg .x13 = BitVec.ofNat 64 (out+8*n) ∧ t.getReg .x14 = 0 ∧
      (∀ i : Fin n, (t.getMem (BitVec.ofNat 64 (out+i.val*8))).toNat =
        half ws sum rank i) ∧
      (∀ a : Word, a.toNat < out ∨ out+8*n ≤ a.toNat → t.getMem a = s.getMem a) ∧
      (∀ r : Reg, r ∈ [.x1,.x2,.x9,.x19,.x31] → t.getReg r = s.getReg r) :=
  run_at placed base width hb s n sum rank out ws tail hn pos hs valid small low high aligned h pc r p dst len ret

def Half : Prop :=
  ∀ (base width : Nat), (base = 0x10000 ∨ base = 0x28000) →
    ∀ (s : MachineState) (n sum rank out : Nat) (w : Fin n → Nat),
    (∀ i : Fin n, 0 < i.val → w i = width) →
    n ≤ 11 → 0 < n → sum ≤ limit base → rank < ways w sum → rank < 2^64 →
    0x42000 ≤ out → out + 8*n ≤ 0x420b0 → out % 8 = 0 →
    Table base width s → s.pc = 0x20b0 → s.getReg .x10 = BitVec.ofNat 64 rank →
    s.getReg .x11 = ptr base n sum → s.getReg .x13 = BitVec.ofNat 64 out →
    s.getReg .x14 = BitVec.ofNat 64 n → (s.getReg .x1).toNat % 2 = 0 →
    ∃ t k c, Steps program s k c t ∧ c ≤ 10*n + 5*sum + 2 ∧ t.pc = s.getReg .x1 ∧
      t.getReg .x13 = BitVec.ofNat 64 (out+8*n) ∧ t.getReg .x14 = 0 ∧
      (∀ i : Fin n, (t.getMem (BitVec.ofNat 64 (out+i.val*8))).toNat =
        half w sum rank i) ∧
      (∀ a : Word, a.toNat < out ∨ out+8*n ≤ a.toNat → t.getMem a = s.getMem a) ∧
      (∀ r : Reg, r ∈ [.x1,.x2,.x9,.x19,.x31] → t.getReg r = s.getReg r)

/-- Caller form with an existential cost. -/
theorem decode : Half := by
  intro base width hb s n sum rank out ws tail hn pos hs valid small low high aligned h pc r p dst len ret
  obtain ⟨t,steps,rest⟩ := run base width hb s n sum rank out ws tail hn pos hs valid small low high aligned h pc r p dst len ret
  exact ⟨t,_,_,steps,le_rfl,rest⟩

#print axioms decode
#print axioms run
end Alias29.U2752.Signer.HalfUpper
