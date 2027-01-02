import VerifierAbsorbGroups
import VerifierAbsorbFields
import VerifierPairs2752

/-! One accepted draw through the last absorbing chain. The output
is ready for the leaf code, including the final three endpoint bits in
the high mask and the six low limbs addressed by x20. -/
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

open Alias29.Images.Startup (nodeLo0 nodeLo1)
open Keygen.RootPackets (Pair)

structure AtLeaf (s z : MachineState) (l : Fin 4) (v : Draw.Entry l.val) (ys : Ends) : Prop
    extends Live s z l v .last 9 ys where
  saved : z.getMem 4400 = s.getReg .x24
  lo : z.getMem 4416 = nodeLo0 (BitVec.ofNat 128 (LayerCheck.sibling s l v))
  hi : z.getMem 4424 = nodeLo1 (BitVec.ofNat 128 (LayerCheck.sibling s l v))
  small : LayerCheck.sibling s l v < LayerCheck.radix l
  tables : RankFront.Loaded z
  records : ∀ p : Word, 8192 ≤ p.toNat → p.toNat < 13824 → z.getMem p = s.getMem p

variable {s t o u w z : MachineState} {l : Fin 4} {v : Draw.Entry l.val}
  {p : Pair} {x : BitVec 144} {ys zs : Ends}

theorem AtLeaf.entry (a : AtLeaf s z l v ys) :
    z.pc = 10772 ∧ z.getReg .x20 = src ((layer l.val).plain+6) 0 ∧
    z.getReg .x25 = BitVec.ofNat 64 ((layer l.val).plain+9) ∧
    (z.getReg .x24).toNat < 2^((layer l.val).plain+9) :=
  ⟨a.pc,a.endpointPtr,a.pos,a.mask⟩

private theorem finish (d : LayerDraw.Decoded s t l x v) (r : LayerCheck.Ready s t o l v)
    (a : Plain.Done s o u l ys) (b : Pairs.Ready s u w l v ys) (c : Live s z l v .last 9 zs)
    (mem : Preserved w z l) : AtLeaf s z l v zs := by
  have keep (j : Word) (lo : 4192 ≤ j.toNat) (hi : j.toNat < 5648) :
      z.getMem j = w.getMem j := mem j (by omega) (by omega) (by omega)
  have cap := (Plain.size l).2
  refine ⟨c,(keep 4400 (by decide) (by decide)).trans b.saved,
    (keep 4416 (by decide) (by decide)).trans b.lo,(keep 4424 (by decide) (by decide)).trans b.hi,
    r.small,?_,?_⟩
  · apply b.tables.keep
    intro q lo _
    unfold RankFront.start at lo
    exact mem q (by omega) (by unfold index; omega) (by omega)
  · intro q lo hi
    rw [mem q (by omega) (by unfold index; omega) (.inl hi),
      b.mem q (Pairs.outside q (.inl hi) l),a.mem q (by omega) (by omega),
      r.mem q (by intro e; rw [e] at lo; contradiction)
        (by intro e; rw [e] at lo; contradiction),
      d.outside q (by omega) (by intro e; rw [e] at lo; contradiction)
        (.inl (by unfold RankFront.output; omega))]

def instructions (l : Fin 4) (x : BitVec 144) (v : Draw.Entry l.val) :=
  let k := (layer l.val).plain
  LayerDraw.rankInstructions l x + 142 + Plain.instructions k (Plain.calls l v k) +
    (Pairs.cost l + 1) + (546 + 21 * total l v)

def cycles (l : Fin 4) (x : BitVec 144) (v : Draw.Entry l.val) :=
  let k := (layer l.val).plain
  LayerDraw.rankCycles l x + 181 + Plain.cycles k (Plain.calls l v k) +
    (Pairs.cost l + 1) + (546 + 153 * total l v)

attribute [local irreducible] allEnds image Riscv.execute

theorem fromDraw (e : LayerDraw.Entry s l p) (bank : RankFront.Loaded s)
    (tab : Selectors s) (h : Hash)
    (ok : Draw.decode l.val (Draw.read (h (LayerDraw.query s l p))) = some v)
    (q : LayerCheck.quotient s l < LayerCheck.fieldRadix l)
    (small : LayerCheck.sibling s l v < LayerCheck.radix l)
    (cover : (layer l.val).Covers v.word) (plain : Plain.Fields s l) (marks : Fields s l) :
    let x := Draw.read (h (LayerDraw.query s l p))
    let ys := Plain.ends h s l v (Plain.marks s l)
    ∃ z, AtLeaf s z l v (allEnds h s l v ys) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + instructions l x v) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel z)).charge (cycles l x v) (1+newV l.val) := by
  intro x ys
  obtain ⟨t,o,u,w,d,r,a,b,_,go⟩ := Pairs.fromDraw e bank h ok q small cover plain
  obtain ⟨z,c,mem,tail⟩ := groups (enter d r a b e.bound tab marks) h
  refine ⟨z,finish d r a b c mem,fun fuel => ?_⟩
  have bill : Plain.calls l v (layer l.val).plain + total l v = newV l.val := Plain.total r.valid
  have eq := go (fuel + (546 + 21 * total l v))
  unfold Trace at tail
  rw [tail,charge_charge,Nat.add_assoc 1,bill] at eq
  unfold instructions
  dsimp only
  rw [← Nat.add_assoc fuel,Nat.add_right_comm fuel]
  exact eq

end Alias29.U2752.Verifier.Absorb
