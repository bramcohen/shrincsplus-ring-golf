import Uniform2752JudgeAllOffer
import SplitDecoder

/-! Statement and proofs; built by the lead before landing.

The pieces of code that `OneSpecAll` (Uniform2752JudgeAllOffer) needs, as specifications with every address, cycle bound, register set and
memory frame a parameter. No layout is proposed.

* `CutCarrySpec image pc next miss ansA ..`: from the answer in memory at `ansA`, the code ends at `next` with the rank `x % nHtx l` in `x5`, `x6`
  as `SplitDecoder.run` expects (`RankProduct.lo`, `RankProduct.hi` of the rank widened to 128 bits) and the layer in `x23`, when
  `x < cutoff l` and the carry matches `U.cr` (`cutAll`); at `miss` otherwise.
* `ScreenSpec image pc yes no dig ..`: reading the digits of a word at `dig` (`plain + 9` words), the code ends at `yes` iff Screened holds, else at `no`.
* `CopySpec`: needed. `SplitDecoder` leaves the digits at `RankFront.output` (`0x4000`); `witAll` reads them at `ADDR_WOTS_DIGS` (`0x1260`).
* `RefuseSpec`: the refusal-counter step: `fail` when the counter is 0, else return with the counter decreased by one.
* `ReturnSpec`: the `miss` target returns to the saved return address.
* `EntrySpec`: the part before the pieces, from `uo` through the hash call to the answer in memory (the one place `Amt` occurs).
* `DecoderStep`: `SplitDecoder.run`'s conclusion, as a hypothesis. `DigitsLink`: the decoder's readback agrees with the memory words at `RankFront.output`.
* `PiecesGiveAll : Prop`: statement only, unproved. Entry, `CutCarrySpec`, the decoder, `ScreenSpec`, `CopySpec`, `RefuseSpec`, `ReturnSpec` and the
  address and cycle side conditions as explicit hypotheses give `OneSpecAll image uo hit fail`. Nothing is assumed beyond the hypotheses.

What each piece must preserve (the hypotheses of `OneSpecJ`, which the invariant `I U pt n j w ra` carries; `InvGives I` lists what it must give):
* `OC U pt t` (the constants of the offer in `x5`, `x9`..`x17`, `x23`, `x27`) and `UFix U t` (the message block words): `OC` is not kept inside the
  pieces (the cut and carry code puts the rank in `x5`, `x6` and the layer in `x23`, as the decoder needs); it is restored by the two pieces
  that return, `RefuseSpec` (counter not 0) and `ReturnSpec`, whose conclusions state `OC U pt t`. `UFix U t` (message block, metadata) is in
  `I`: no piece writes it (outside every frame).
* `Val t pt w` (the partner's value at `pt`) and `Val s (fixA pt) v`: memory of `offR F pt` does not include `pt .. pt + 16` in the frames of the
  pieces other than the entry, so no piece writes it.
* `ub t 120` (the counter): untouched by every piece except `RefuseSpec`, which writes `j - 1`.
* `x26 = n` (offers left) and `x1` (the return address, `InvGives`): preserved by all pieces (outside every clobber set).
* the frame `MemEqOutside (offR F pt)` and `RegsPreserved offClob`: each piece's frame lies inside (`Covers`), their composition is the offer's.

Which pieces exist on main with a specification: the decoder, `SplitDecoder.run` (src/SplitDecoder.lean). None of the others:
`CutCarrySpec` (the cutoff comparison, the division by `nHtx`, the remainder by `carryT`, the rank in the registers), `ScreenSpec`,
`CopySpec`, `RefuseSpec`, `ReturnSpec` and `EntrySpec` have no code with a specification yet. -/
set_option autoImplicit false
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr.Z

set_option maxRecDepth 8000

/-! ### Words in memory (every address is a parameter) -/

/-- The 256-bit answer `a` sits in memory at `addr`: four words of 8 bytes, least significant first. -/
def AnsAt (s : MachineState) (addr : Nat) (a : BitVec 256) : Prop :=
  ∀ i : Fin 4, s.getMem (BitVec.ofNat 64 (addr + 8 * i.val)) = a.extractLsb' (64 * i.val) 64

/-- The digits of the word `w` of layer `l` sit in memory at `addr`: one word of 8 bytes per digit, `plain + 9` digits. -/
def WordAt (s : MachineState) (addr l : Nat) (w : (_root_.Uniform2752.CountScreen.layer l).Word) : Prop :=
  ∀ i < (_root_.Uniform2752.CountScreen.layer l).plain + 9,
    s.getMem (BitVec.ofNat 64 (addr + 8 * i)) = BitVec.ofNat 64 ((List.ofFn w).getD i 0)

/-- The rank that goes to the decoder: `x % nHtx l` as a 112-bit value. -/
def rankZ (l : Nat) (a : BitVec 256) : BitVec 112 :=
  BitVec.ofNat 112 (hWotsX a % _root_.Uniform2752.SignerTables.nHtx l)

/-- The state invariant of the offer that the pieces carry: a predicate on the leaf `U`, the partner's place `pt`, the offer count `n`,
the refusals left `j`, the partner's value `w`, the return address `ra` and the machine state. -/
abbrev Inv := Up → Nat → Nat → Nat → Node → Word → MachineState → Prop

/-- The hypotheses of `OneSpecJ` on the starting state, in the order of `OneSpecJ`. -/
def OfferHyps (s : MachineState) (uo : Word) (U : Up) (F pt e n j : Nat) (v w : Node) : Prop :=
  s.pc = uo ∧ UpOK U ∧ UFix U s ∧ OC U pt s ∧ (pt = UB + 16 ∨ pt = UB + 32) ∧ ub s 136 = BitVec.ofNat 64 pt ∧
    s.getReg .x2 = BitVec.ofNat 64 F ∧ F % 8 = 0 ∧ MS_TAB_END + 48 ≤ F ∧ F + 144 ≤ U.m ∧ s.getReg .x1 &&& ~~~1#64 = s.getReg .x1 ∧
    s.getReg .x21 = BitVec.ofNat 64 e ∧ e % 8 = 0 ∧ 0x110000 ≤ e ∧ e + 24 ≤ MS_TAB_END ∧ Val s e w ∧ Val s (fixA pt) v ∧
    s.getReg .x26 = BitVec.ofNat 64 (n + 1) ∧ n < 2 ^ 32 ∧ ub s 120 = BitVec.ofNat 64 j ∧ j < 2 ^ 32

/-! ### The pieces -/

/-- **Entry.** From `uo`, the hash call returns at `entry` with the answer `a` at `ansA`, the invariant `I` established, within
`cyc` own cycles (the call itself is not counted), registers outside `clob` and memory outside `fr` unchanged. -/
def EntrySpec (image : Image) (uo entry : Word) (ansA : Nat) (cyc : Nat) (I : Inv) (clob : List Reg) (fr : Nat → Nat → List (Nat × Nat)) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt e n j : Nat) (v w : Node), OfferHyps s uo U F pt e n j v w →
    Amt image s (hQuery (msgQ U pt v w)) cyc fun t a κ m =>
      m = 1 ∧ κ ≤ cyc ∧ t.pc = entry ∧ AnsAt t ansA a ∧ I U pt n j w (s.getReg .x1) t ∧
        RegsPreserved clob s t ∧ MemEqOutside (fr F pt) s t

/-- **Cutoff and carry.** From `pc`, with the answer `a` at `ansA`: the code ends at `next` with the rank `x % nHtx l` in `x5`, `x6` (as the
decoder expects them) and the layer in `x23` when `x < cutoff l` and the carry `x / nHtx l % carryT l` equals `U.cr`, and at `miss` otherwise. -/
def CutCarrySpec (image : Image) (pc next miss : Word) (ansA : Nat) (cyc : Nat) (I : Inv)
    (clob : List Reg) (fr : Nat → Nat → List (Nat × Nat)) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt n j : Nat) (w : Node) (ra : Word) (a : BitVec 256),
    s.pc = pc → UpOK U → I U pt n j w ra s → AnsAt s ansA a →
    ∃ (t : MachineState) (ni k : Nat), k ≤ cyc ∧ Steps image s ni k t ∧ RegsPreserved clob s t ∧ MemEqOutside (fr F pt) s t ∧
      I U pt n j w ra t ∧ AnsAt t ansA a ∧
      (cutAll U.y U.cr a →
        t.pc = next ∧ t.getReg .x23 = BitVec.ofNat 64 U.y ∧
          t.getReg .x5 = _root_.Alias29.U2752.RankProduct.lo ((rankZ U.y a).setWidth 128) ∧
          t.getReg .x6 = _root_.Alias29.U2752.RankProduct.hi ((rankZ U.y a).setWidth 128)) ∧
      (¬ cutAll U.y U.cr a → t.pc = miss)

/-- **Screened test.** From `pc`, reading the digits of the word `w` of layer `l` at `dig` (`plain + 9` words): the code ends at `yes` iff the word
is Screened (nine-chain cover, starts at most 2, cut digit at layer 3) and at `no` otherwise. -/
def ScreenSpec (image : Image) (pc yes no : Word) (dig : Nat) (cyc : Nat) (I : Inv)
    (clob : List Reg) (fr : Nat → Nat → List (Nat × Nat)) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt n j : Nat) (w : Node) (ra : Word)
    (wd : (_root_.Uniform2752.CountScreen.layer U.y).Word),
    s.pc = pc → UpOK U → I U pt n j w ra s → WordAt s dig U.y wd →
    ∃ (t : MachineState) (ni k : Nat), k ≤ cyc ∧ Steps image s ni k t ∧ RegsPreserved clob s t ∧ MemEqOutside (fr F pt) s t ∧
      I U pt n j w ra t ∧ WordAt t dig U.y wd ∧
      ((_root_.Uniform2752.CountScreen.layer U.y).Screened wd → t.pc = yes) ∧
      (¬ (_root_.Uniform2752.CountScreen.layer U.y).Screened wd → t.pc = no)

/-- **Copy** (needed: the decoder writes at `RankFront.output`, the offer's witness is read at `ADDR_WOTS_DIGS`). The digits of the word `wd` at
`src` are copied to `dst`, and the code ends at `next`. -/
def CopySpec (image : Image) (pc next : Word) (src dst : Nat) (cyc : Nat) (I : Inv)
    (clob : List Reg) (fr : Nat → Nat → List (Nat × Nat)) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt n j : Nat) (w : Node) (ra : Word)
    (wd : (_root_.Uniform2752.CountScreen.layer U.y).Word),
    s.pc = pc → UpOK U → I U pt n j w ra s → WordAt s src U.y wd →
    ∃ (t : MachineState) (ni k : Nat), k ≤ cyc ∧ Steps image s ni k t ∧ RegsPreserved clob s t ∧ MemEqOutside (fr F pt) s t ∧
      I U pt n j w ra t ∧ t.pc = next ∧ WordAt t dst U.y wd

/-- **Refusal counter.** A refused word: with `j` refusals left at `cnt`, the code ends at `fail` when `j = 0`, else returns to `ra` with `cnt`
holding `j - 1` and the invariant for `j - 1`. -/
def RefuseSpec (image : Image) (pc fail : Word) (cnt : Nat) (cyc : Nat) (I : Inv)
    (clob : List Reg) (fr : Nat → Nat → List (Nat × Nat)) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt n j : Nat) (w : Node) (ra : Word),
    s.pc = pc → UpOK U → I U pt n j w ra s → j < 2 ^ 32 → s.getMem (BitVec.ofNat 64 cnt) = BitVec.ofNat 64 j →
    ∃ (t : MachineState) (ni k : Nat), k ≤ cyc ∧ Steps image s ni k t ∧ RegsPreserved clob s t ∧ MemEqOutside (fr F pt) s t ∧
      (j = 0 → t.pc = fail ∧ I U pt n j w ra t) ∧
      (j ≠ 0 → t.pc = ra ∧ OC U pt t ∧ I U pt n (j - 1) w ra t ∧ t.getMem (BitVec.ofNat 64 cnt) = BitVec.ofNat 64 (j - 1))

/-- **Return** (the `miss` target): from `pc` the code returns to `ra` with the invariant kept. -/
def ReturnSpec (image : Image) (pc : Word) (cyc : Nat) (I : Inv) (clob : List Reg) (fr : Nat → Nat → List (Nat × Nat)) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt n j : Nat) (w : Node) (ra : Word),
    s.pc = pc → UpOK U → I U pt n j w ra s →
    ∃ (t : MachineState) (ni k : Nat), k ≤ cyc ∧ Steps image s ni k t ∧ RegsPreserved clob s t ∧ MemEqOutside (fr F pt) s t ∧
      t.pc = ra ∧ OC U pt t ∧ I U pt n j w ra t

/-- The decoder step as it is stated on main: `SplitDecoder.run`'s conclusion. -/
def DecoderStep (image : Image) (pc : Word) (I : Inv) : Prop :=
  ∀ (s : MachineState) (U : Up) (pt n j : Nat) (w : Node) (ra : Word) (hy : U.y < 4) (z : BitVec 112),
    s.pc = pc → I U pt n j w ra s →
    _root_.Alias29.U2752.RankFront.Loaded s →
    s.getReg .x23 = BitVec.ofNat 64 U.y → z.toNat < _root_.Uniform2752.CountScreen.newNX U.y →
    s.getReg .x5 = _root_.Alias29.U2752.RankProduct.lo (z.setWidth 128) →
    s.getReg .x6 = _root_.Alias29.U2752.RankProduct.hi (z.setWidth 128) →
    ∃ t : MachineState, Steps image s (_root_.Alias29.U2752.SplitDecoder.instructions ⟨U.y, hy⟩ z)
        (_root_.Alias29.U2752.SplitDecoder.cycles ⟨U.y, hy⟩ z) t ∧
      _root_.Alias29.U2752.SplitDecoder.Done s t ⟨U.y, hy⟩ z

/-- The decoder's readback agrees with the words of the memory at `RankFront.output`. -/
def DigitsLink : Prop :=
  ∀ (t : MachineState) (l : Fin 4) (wd : (_root_.Uniform2752.CountScreen.layer l.val).Word),
    _root_.Alias29.U2752.SplitDecoder.digits t l = wd → WordAt t _root_.Alias29.U2752.RankFront.output l.val wd

/-- What the invariant `I` must give: the offer's own conditions of `OneSpecJ` (`UFix`, `x26`, `Val`, the counter word, the return address in `x1`)
and the loaded decoder tables, and `UFix`; each piece preserves it (the pieces' specifications carry `I` from the start state to the end state). -/
def InvGives (I : Inv) : Prop :=
  ∀ (U : Up) (pt n j : Nat) (w : Node) (ra : Word) (t : MachineState), I U pt n j w ra t →
    UFix U t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ Val t pt w ∧ ub t 120 = BitVec.ofNat 64 j ∧ t.getReg .x1 = ra ∧
      _root_.Alias29.U2752.RankFront.Loaded t

/-- The decoder keeps the invariant: registers outside `SplitDecoder.clobber` and memory outside `frD` are unchanged by it. -/
def DecoderKeeps (I : Inv) (frD : Nat → Nat → List (Nat × Nat)) : Prop :=
  ∀ (s t : MachineState) (U : Up) (F pt n j : Nat) (w : Node) (ra : Word) (l : Fin 4) (z : BitVec 112),
    I U pt n j w ra s → _root_.Alias29.U2752.SplitDecoder.Done s t l z → MemEqOutside (frD F pt) t s →
    I U pt n j w ra t

/-- `fr` stays inside the memory of an offer: outside `offR F pt` implies outside `fr F pt`. -/
def Covers (outer inner : List (Nat × Nat)) : Prop :=
  ∀ a : Word, (∀ rng ∈ outer, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → ∀ rng ∈ inner, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat

/-- **The composition.** Statement only, unproved (a `Prop` that nothing uses yet: no proof and no axiom is needed).
With every address and cycle count a parameter: the entry (hash call, answer at `ansA`), `CutCarrySpec` to the decoder at `pDec`
(`SplitDecoder.run`'s conclusion, with the return `pDec + 292` equal to the screen's start `pScr`), `ScreenSpec` reading at `RankFront.output`
with `yes = pCopy`, `CopySpec` to `dstA = ADDR_WOTS_DIGS` ending at `hit`, `no = pRef` with `RefuseSpec` (`fail`, or return with the counter
decreased), and `miss = pRet` with `ReturnSpec`; the side conditions are the explicit hypotheses: the counter address is `UB + 120`,
`dstA = 0x1260`, the decoder's frame and every piece's registers and memory lie inside `offClob` and `offR F pt`, and the cycle sums are
within `48 + cW1` on the accepted and refused paths and within `48` on the missed path. -/
def PiecesGiveAll : Prop :=
  ∀ (image : Image) (uo hit fail pCut pDec pScr pCopy pRef pRet : Word) (ansA dstA cntA : Nat) (I : Inv)
    (c0 cCC cSc cCp cRf cRt : Nat) (clob0 clobCC clobSc clobCp clobRf clobRt : List Reg)
    (fr0 frCC frSc frCp frRf frRt frD : Nat → Nat → List (Nat × Nat)),
    EntrySpec image uo pCut ansA c0 I clob0 fr0 →
    CutCarrySpec image pCut pDec pRet ansA cCC I clobCC frCC →
    DecoderStep image pDec I →
    pDec + 292#64 = pScr →
    ScreenSpec image pScr pCopy pRef _root_.Alias29.U2752.RankFront.output cSc I clobSc frSc →
    CopySpec image pCopy hit _root_.Alias29.U2752.RankFront.output dstA cCp I clobCp frCp →
    RefuseSpec image pRef fail cntA cRf I clobRf frRf →
    ReturnSpec image pRet cRt I clobRt frRt →
    DigitsLink → InvGives I → DecoderKeeps I frD →
    cntA = UB + 120 → dstA = 0x1260 →
    (∀ cl ∈ [clob0, clobCC, clobSc, clobCp, clobRf, clobRt, _root_.Alias29.U2752.SplitDecoder.clobber], ∀ r ∈ cl, r ∈ offClob) →
    (∀ F pt, (pt = UB + 16 ∨ pt = UB + 32) →
      ∀ fr ∈ [fr0, frCC, frSc, frCp, frRf, frRt, frD], Covers (offR F pt) (fr F pt)) →
    (∀ l : Fin 4, c0 + cCC + _root_.Alias29.U2752.SplitDecoder.allowance l + cSc + cCp ≤ 48 + cW1) →
    (∀ l : Fin 4, c0 + cCC + _root_.Alias29.U2752.SplitDecoder.allowance l + cSc + cRf ≤ 48 + cW1) →
    c0 + cCC + cRt ≤ 48 →
    OneSpecAll image uo hit fail


#print axioms PiecesGiveAll
#print axioms OfferHyps

end Alias29.Images.FieldTree.Sr.UO
