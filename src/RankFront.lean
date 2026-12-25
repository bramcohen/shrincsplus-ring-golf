import RankFrontCode
import RankFrontLayout
import ResidualDivision2752

/-! §3.4. From the layer and a two-word rank to both digit scans'
register inputs, in one contiguous RV64 path. Fall-through and cycle
cost hold even for an invalid rank. Only a valid input has the
quotient/remainder interpretation required by the half-decoders. -/

namespace Alias29.U2752.RankFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.Rank.WordScan SuffixBank
open Uniform2752.CountScreen (newNX newV)
set_option autoImplicit false
set_option maxRecDepth 6000
attribute [local irreducible] build choose lookup quotient Rank.words

def code := setup ++ RankProduct.code ++ RankDivision.code

theorem length : code.length = 45 := rfl

/-- With these 180 code bytes and 85,248 data bytes, count all
remaining instructions and data against the strict image limit. -/
theorem space {image : Image} {a b : List (BitVec 32)} {pre : List Byte}
    (words : image.code = a ++ code ++ b) (placement : image.data = pre ++ data) :
    image.byteSize < MAX_PROGRAM_BYTES ↔ 4*(a.length+b.length) + pre.length < 963148 := by
  rw [budget placement, words, List.length_append, List.length_append, length]
  omega

def bucket (l : Fin 4) (z : Wide) :=
  choose (build (Rank.left (widths l))).table (build (Rank.right (widths l))).table (target l) z

def instructions (l : Fin 4) (z : Wide) :=
  14 + RankProduct.instructions (target l) (bucket l z).1 + 705

def cycles (l : Fin 4) (z : Wide) :=
  14 + RankProduct.cycles (target l) (bucket l z).1 + 705

def allowance (l : Fin 4) := 728 + 18*newV l.val

theorem costs : [0,1,2,3].map allowance = [8558,7856,8540,7874] := by decide +kernel

def clobber : List Reg := [.x6,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,
  .x19,.x20,.x21,.x22]

/-- x10 and x11 are the two half-ranks, x13 and x14 their sums. -/
def Selected (t : MachineState) (l : Fin 4) (z : Wide) : Prop :=
  let p := bucket l z
  let d := lookup (build (Rank.right (widths l))).table (target l - p.1)
  (t.getReg .x10,t.getReg .x11) = quotient p.2 d ∧
    t.getReg .x13 = p.1 ∧ t.getReg .x14 = target l - p.1

structure Done (s t : MachineState) (l : Fin 4) (z : Wide) : Prop where
  pc : t.pc = s.pc + 180#64
  regs : RegsPreserved clobber s t
  mem : ∀ a, t.getMem a = s.getMem a
  cursors : Cursors t l
  price : cycles l z ≤ allowance l
  valid : z.toNat < newNX l.val → Selected t l z

variable {im : Image} {s t v : MachineState} {l : Fin 4} {z : Wide}

theorem Done.loaded (out : Done s t l z) (h : Loaded s) : Loaded t :=
  h.keep (fun a _ _ => out.mem a)

private theorem divide {base : Word} (block : CodeAt im base RankDivision.code)
    (here : t.pc = base)
    (out : RankProduct.Output s t (target l) (build (Rank.right (widths l))).table
      (bucket l z)) :
    ∃ v, Steps im t 705 705 v ∧ RankDivision.Exit t v base ∧
      (z.toNat < newNX l.val → Selected v l z) := by
  by_cases valid : z.toNat < newNX l.val
  · have hz : z.toNat < (Rank.words (widths l) (target l).toNat).card := by
      rw [(decoder l 0).2]
      exact valid
    obtain ⟨v,run,state,eq⟩ := RankDivision.runSelected block here
      (SuffixBank.left l).fits (SuffixBank.right l).fits (target l) z
      ((target_eq l).trans_lt (shape l).1) hz out.lower out.upper out.divisor out.left out.right
    exact ⟨v,run,state,fun _ => eq⟩
  · obtain ⟨v,run,state,_⟩ := RankDivision.run block here
    exact ⟨v,run,state,fun h => (valid h).elim⟩

/-- The only live register inputs are x23 = layer, x5 = low, x6 = high.
The descriptor cursors are prepared once, before the two internal loops. -/
theorem run (hc : CodeAt im s.pc code) (h : Loaded s)
    (index : s.getReg .x23 = BitVec.ofNat 64 l.val)
    (lower : s.getReg .x5 = RankProduct.lo z) (upper : s.getReg .x6 = RankProduct.hi z) :
    ∃ t, Steps im s (instructions l z) (cycles l z) t ∧ Done s t l z := by
  have hd : CodeAt im (s.pc + 132#64) RankDivision.code := CodeAt.sub hc 33 12 (by decide)
  have init : CodeAt im s.pc setup := by
    have first : CodeAt im (s.pc + 0#64) setup := CodeAt.sub hc 0 14 (by decide)
    rwa [BitVec.add_zero] at first
  obtain ⟨p,enter,prep⟩ := prepare init h index
  have scan : CodeAt im p.pc RankProduct.code := by
    rw [prep.pc]
    exact CodeAt.sub hc 14 19 (by decide)
  obtain ⟨u,walk,out,_,price⟩ := RankProduct.run scan prep.tables
    ((target_eq l).trans_lt (shape l).1) prep.scale (prep.lo.trans lower) (prep.hi.trans upper)
  have pc : u.pc = s.pc + 132#64 := by rw [out.pc, prep.pc, BitVec.add_assoc]; rfl
  obtain ⟨t,div,state,valid⟩ := divide (l := l) (z := z) hd pc out
  have kept : RegsPreserved RankProduct.clobber p t :=
    out.regs.trans state.regs (by decide) (by decide)
  refine ⟨t,(enter.trans walk).trans div, ?_, prep.regs.trans kept (by decide) (by decide),
    ?_, ⟨(kept .x19 (by decide)).trans prep.cursors.descriptors,
      (kept .x20 (by decide)).trans prep.cursors.out,
      (kept .x21 (by decide)).trans prep.cursors.first,
      (kept .x22 (by decide)).trans prep.cursors.second⟩, ?_, valid⟩
  · rw [state.pc, BitVec.add_assoc]
    rfl
  · intro a
    change t.mem a = _
    rw [state.mem]
    exact (out.mem a).trans (prep.mem a)
  · unfold cycles allowance bucket
    rw [target_eq l] at price
    omega

#print axioms space
#print axioms costs
#print axioms run
#print axioms Done.loaded
end Alias29.U2752.RankFront
