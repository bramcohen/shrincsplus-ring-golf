import SplitDecoderRows

/-! §3.4. A complete reference split decoder, from x23 = layer and
x6:x5 = in-range rank to the actual output words in verification
memory. All internal PCs and register, row and descriptor handoffs
follow from one code block and the loaded RankFront.data. -/

namespace Alias29.U2752.SplitDecoder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.Rank.WordScan
open Uniform2752.CountScreen (layer newV newNX unrank unrank_ok)
open SuffixBank DigitCaller
open RankFront (output desc start)
set_option autoImplicit false
set_option maxRecDepth 6000
attribute [local irreducible] build choose quotient lookup Rank.words

def code := RankFront.code ++ Pair.code

theorem length : code.length = 73 := rfl

theorem space {image : Image} {a b : List (BitVec 32)} {pre : List Byte}
    (words : image.code = a ++ code ++ b) (placement : image.data = pre ++ RankFront.data) :
    image.byteSize < MAX_PROGRAM_BYTES ↔ 4*(a.length+b.length) + pre.length < 963036 := by
  rw [RankFront.budget placement, words, List.length_append, List.length_append, length]
  omega

def cost (l : Fin 4) := Pair.charge (first l+second l) (target l).toNat
def instructions (l : Fin 4) (z : BitVec 112) :=
  RankFront.instructions l (z.setWidth 128) + cost l
def cycles (l : Fin 4) (z : BitVec 112) := RankFront.cycles l (z.setWidth 128) + cost l
def allowance (l : Fin 4) := RankFront.allowance l + cost l

theorem costs :
    [0,1,2,3].map allowance = [11928,10968,11903,10993] ∧
    ([0,1,2,3].map allowance).sum = 45792 := by decide +kernel

def readback (s : MachineState) (n : Nat) : Values n :=
  fun i => s.getMem (BitVec.ofNat 64 (output + 8*i.val))

def digits (s : MachineState) (l : Fin 4) :=
  unpack (readback s ((layer l.val).plain + 9))

def clobber : List Reg := .x1 :: RankFront.clobber

structure Done (s t : MachineState) (l : Fin 4) (z : BitVec 112) : Prop where
  pc : t.pc = s.pc + 292#64
  regs : RegsPreserved clobber s t
  frame : Frame s t output (first l+second l)
  price : cycles l z ≤ allowance l
  words : digits t l = unrank (layer l.val) z.toNat

variable {im : Image} {s t : MachineState} {l : Fin 4} {z : BitVec 112}

/-- Reuse the same suffix bank and descriptors for all later layers. -/
theorem Done.keep (out : Done s t l z) (h : RankFront.Loaded s) : RankFront.Loaded t :=
  h.keep (fun a ha _ => out.frame a (Or.inr ((separated l).1.trans ha)))

/-- The actual memory supplies all the digit counts for this layer. -/
theorem Done.total (out : Done s t l z) (valid : z.toNat < newNX l.val) :
    (∀ i, digits t l i < (layer l.val).widths i) ∧
    (∑ i, digits t l i) = newV l.val ∧ CountScreen.rank (layer l.val) (digits t l) = z.toNat := by
  rw [out.words]
  exact unrank_ok l.isLt valid

private theorem finish {p : MachineState}
    (codeAt : CodeAt im p.pc Pair.code) (h : RankFront.Loaded s)
    (valid : z.toNat < newNX l.val) (front : RankFront.Done s p l (z.setWidth 128)) :
    ∃ t, Steps im p (cost l) (cost l) t ∧ Pair.Done p t (desc l) output
      (runSplit (widths l) (target l) (z.setWidth 128)) := by
  obtain ⟨ls,rs⟩ := both (front.loaded h) l
  have small := (target_eq l).trans_lt (shape l).1
  have ok : (z.setWidth 128).toNat < (Rank.words (widths l) (target l).toNat).card := by
    rw [(decoder l z).2, BitVec.toNat_setWidth_of_le (by decide)]
    exact valid
  have selected := front.valid (by rwa [BitVec.toNat_setWidth_of_le (by decide)])
  exact Pair.runSelected (target l) (z.setWidth 128) codeAt (by decide)
    ((separated l).1.trans (by decide : start ≤ MEMORY_BYTES)) ls rs
    ⟨front.cursors.descriptors,front.cursors.out,front.cursors.first⟩ front.cursors.second
    (left l).fits (right l).fits small ok selected

theorem continueAt {p : MachineState} (hc : CodeAt im s.pc code)
    (h : RankFront.Loaded s) (valid : z.toNat < newNX l.val)
    (enter : Steps im s (RankFront.instructions l (z.setWidth 128))
      (RankFront.cycles l (z.setWidth 128)) p)
    (primed : RankFront.Done s p l (z.setWidth 128)) :
    ∃ t, Steps im s (instructions l z) (cycles l z) t ∧ Done s t l z := by
  have body : CodeAt im p.pc Pair.code := by
    rw [primed.pc]
    exact CodeAt.sub hc 45 28 (by decide)
  obtain ⟨t,leave,done⟩ := finish body h valid primed
  refine ⟨t,enter.trans leave,?_,primed.regs.trans done.regs (by decide) (by decide),
    fun a ha => (done.frame a ha).trans (primed.mem a),
    Nat.add_le_add_right primed.price _,?_⟩
  · rw [done.pc, primed.pc, BitVec.add_assoc]
    rfl
  · have eq : List.ofFn (readback t (first l+second l)) =
        List.ofFn (Unrank.decode l (RankTests.scaled VerifyPlan.candidate l) z) :=
      (congrArg List.ofFn (funext done.readback)).trans (decoder l z).1.symm
    rw [show first l + second l = (layer l.val).plain + 9 by unfold first second; omega] at eq
    rw [digits, List.ofFn_injective eq, Unrank.decode_eq l _ rfl z valid]

theorem headCode (hc : CodeAt im s.pc code) : CodeAt im s.pc RankFront.code := by
  have first : CodeAt im (s.pc + 0#64) RankFront.code := CodeAt.sub hc 0 45 (by decide)
  rwa [BitVec.add_zero] at first

/-- The right-hand stream starts exactly where the left call returns.
No check of the signer's screening condition is needed. -/
theorem run (hc : CodeAt im s.pc code) (h : RankFront.Loaded s)
    (index : s.getReg .x23 = BitVec.ofNat 64 l.val)
    (valid : z.toNat < newNX l.val)
    (lower : s.getReg .x5 = RankProduct.lo (z.setWidth 128))
    (upper : s.getReg .x6 = RankProduct.hi (z.setWidth 128)) :
    ∃ t, Steps im s (instructions l z) (cycles l z) t ∧ Done s t l z := by
  obtain ⟨p,enter,primed⟩ := RankFront.run (headCode hc) h index lower upper
  exact continueAt hc h valid enter primed

#print axioms space
#print axioms costs
#print axioms run
#print axioms Done.keep
#print axioms Done.total
end Alias29.U2752.SplitDecoder
