import LowerLeafPrf
import LeafValues2752

/-! From the PRF response array to the group coefficient table on all
three lower signer paths. These statements include the output-port
instruction immediately before the first leaf. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Signer.Scan.Attached (Layer)
open LeafMark (Runs)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1150000

def site : Layer → LeafPoly.Site | .ht0 => .ht0 | .ht1 => .ht1 | .ht2 => .ht2
def limbs (l : Layer) (g : Nat) := 8 * calls l g
def digits (l : Layer) (g : Nat) := 2 * size l g + 1
def conversionSteps (l : Layer) (g : Nat) := (10 + 45*limbs l g)*digits l g + 1
def conversionCycles (l : Layer) (g : Nat) := (10 + 66*limbs l g)*digits l g + 1

def replies (h : Hash) (l : Layer) (seed : BitVec 128) (tree : Word) (g : Nat) :=
  List.ofFn fun i : Fin (calls l g) => reply h l seed tree g i.val

theorem image_eq (l : Layer) : (site l).image = Signer.image := by cases l <;> rfl
theorem coefficient_eq (l : Layer) : (site l).coefficient = coefficient l := by cases l <;> rfl

variable {h : Hash} {l : Layer} {s t : MachineState} {seed : BitVec 128} {tree : Word} {g : Nat}

theorem count_replies : (replies h l seed tree g).length = calls l g := List.length_ofFn

theorem Coefficients.replies_eq (q : Coefficients h l s seed tree g) :
    LeafPoly.Answers s (replies h l seed tree g) := by
  intro j hj
  rw [count_replies] at hj
  have e : (replies h l seed tree g).getD j 0 = reply h l seed tree g j := by
    simp [replies,List.getD_eq_getElem?_getD,hj]
  rw [e]
  exact q.data j hj

theorem convert_values (q : Coefficients h l s seed tree g)
    (mem : t.mem = LeafPoly.convert (limbs l g) (digits l g) 0 s.mem) :
    LeafPoly.Coefficients t (digits l g) (joinAns (replies h l seed tree g)) := by
  have b : calls l g ≤ 13 := by unfold calls size; omega
  have len : (replies h l seed tree g).length ≤ 13 := count_replies.trans_le b
  have inp := q.replies_eq.input len
  have fit := joinAns_lt (replies h l seed tree g)
  rw [count_replies,show 64 * (4 * calls l g) = 32 * limbs l g by unfold limbs; omega] at fit
  rw [count_replies] at inp
  have small : 0 + digits l g ≤ 25 := by unfold digits size; omega
  obtain ⟨-,vals,-⟩ := LeafPoly.convert_exact (i := 0) (digits l g)
    (by unfold limbs; omega) fit small inp
  intro i hi
  change LeafPoly.read t.mem i = _
  rw [mem]
  simpa only [Nat.zero_add] using vals i hi

private theorem set_output (pc : s.pc = (site l).coefficient + 60) (src : s.getReg .x10 = 0x2000) :
    Steps (site l).image s 1 1 ((s.setReg .x12 0x2040).setPC (leafPC l)) := by
  have f : fetch (site l).image s = some (.base (.ADDI .x12 .x10 64)) :=
    (CodeAt.fetch_at (site l).coef_at 15 0x04050613 rfl s pc).trans rfl
  refine .step f ?_ (.refl _)
  rw [classify_sound (m := .alu .x12 .add (.reg .x10) (.imm 64)) rfl, Micro.exec,
    BinOp.eval, Src.eval, Src.eval, pc, src]
  cases l <;> rfl

/-- A leaf in group g at position i, with all of its group's coefficients. -/
structure AtLeaf (h : Hash) (l : Layer) (s : MachineState) (seed : BitVec 128) (tree : Word)
    (g i : Nat) : Prop where
  pc : s.pc = leafPC l
  ports : LeafMark.Ports s
  top : s.getReg .x8 = LeafPoly.coeff (digits l g)
  triples : s.getReg .x3 = BitVec.ofNat 64 (0x80000 + 72*(12*g+i))
  leaf : s.getReg .x4 = BitVec.ofNat 64 (12*g+i)
  leaves : s.getReg .x7 = BitVec.ofNat 64 (size l g)
  offset : s.getReg .x27 = BitVec.ofNat 64 i
  index : s.getMem 0x2008 = tree
  values : LeafPoly.Coefficients s (digits l g) (joinAns (replies h l seed tree g))

theorem convert (q : Coefficients h l s seed tree g) :
    ∃ t, Steps Signer.image s (conversionSteps l g) (conversionCycles l g) t ∧
      AtLeaf h l t seed tree g 0 ∧ RegsPreserved (.x12 :: LeafPoly.coefRegs) s t ∧
      (∀ p, LeafPoly.OutsideCoeffs p → t.getMem p = s.getMem p) ∧
      t.mem = LeafPoly.convert (limbs l g) (digits l g) 0 s.mem := by
  have lengths : 0 < limbs l g ∧ limbs l g ≤ 104 := by unfold limbs calls size; omega
  have small : 0 + digits l g ≤ 25 := by unfold digits size; omega
  have pc : s.pc = (site l).coefPC (digits l g) := by
    rw [LeafPoly.Site.coefPC,if_neg (by unfold digits; omega),coefficient_eq]
    exact q.pc
  have stop : s.getReg .x12 = LeafPoly.limb (limbs l g) := by
    rw [q.stop,TreeLeaf.dst,LeafPoly.limb,limbs]
    congr 1
    omega
  obtain ⟨u,r,upc,regs,top,frame,data⟩ := LeafPoly.Site.convert_run (i := 0) (digits l g)
    small lengths.1 lengths.2 pc q.coefs q.digits stop ⟨q.answers,q.radix,q.middle,q.high,q.divisor⟩
  rw [Nat.zero_add] at top
  have port := set_output upc ((regs _ (by decide)).trans q.src)
  let t := (u.setReg .x12 0x2040).setPC (leafPC l)
  have keep : RegsPreserved [.x12] u t := by
    intro x hx
    have ne : Reg.x12 ≠ x := by rintro rfl; exact hx (by decide)
    exact MachineState.getReg_setReg_ne _ _ _ _ ne
  have kept : RegsPreserved (.x12 :: LeafPoly.coefRegs) s t := regs.trans keep (by decide) (by decide)
  have trace := r.trans port
  rw [image_eq] at trace
  have idx : t.getMem 0x2008 = tree :=
    (frame _ ⟨.inl (by decide),.inl (by decide)⟩).trans q.index
  exact ⟨t,trace,⟨rfl,⟨(kept _ (by decide)).trans q.zero,(kept _ (by decide)).trans q.src,
    (kept _ (by decide)).trans q.bytes,rfl,(kept _ (by decide)).trans q.divisor⟩,
    (keep _ (by decide)).trans top,(kept _ (by decide)).trans q.triples,
    (kept _ (by decide)).trans q.leaf,(kept _ (by decide)).trans q.leaves,
    (kept _ (by decide)).trans q.position,idx,convert_values (t := t) q data⟩,kept,frame,data⟩

def OutsideGroup (p : Word) :=
  (p.toNat < 0x2000 ∨ 0x2040 ≤ p.toNat) ∧ LeafPoly.OutsideCoeffs p

structure Kept (s t : MachineState) : Prop where
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  frame : ∀ p, OutsideGroup p → t.getMem p = s.getMem p

private theorem through {a b : Nat} (run : ∃ u, Runs .sign h s u a b (calls l g) ∧
    Coefficients h l u seed tree g ∧ Preserved l s u g) :
    ∃ t, Runs .sign h s t (a + conversionSteps l g) (b + conversionCycles l g) (calls l g) ∧
      AtLeaf h l t seed tree g 0 ∧ Kept s t := by
  obtain ⟨u,r,q,p⟩ := run
  obtain ⟨t,c,e,regs,frame,-⟩ := convert q
  have total := LeafAll.join r (LeafAll.steps (m := .sign) c)
  refine ⟨t,total,e,
    (regs _ (by decide)).trans p.link,(regs _ (by decide)).trans p.stack,?_⟩
  intro z hz
  have b := hz.2.1
  unfold LeafPoly.OutsideAnswers at b
  exact (frame z hz.2).trans (p.frame z hz.1 (by unfold calls size; omega))

theorem through_group (h : Hash) (ready : Ready l s g tree) (hg : g < groups l)
    (sk : TreeLeaf.Seed s seed) :
    ∃ t, Runs .sign h s t (prfSteps l g + conversionSteps l g)
      (prfCycles l g + conversionCycles l g) (calls l g) ∧
      AtLeaf h l t seed tree g 0 ∧ Kept s t :=
  through (run_group h ready hg sk)

theorem first_leaf (h : Hash) (pc : s.pc = base l) :
    ∃ t, Runs .sign h s t (7 + prfSteps l 0 + conversionSteps l 0)
      (7 + prfCycles l 0 + conversionCycles l 0) (calls l 0) ∧
      AtLeaf h l t (s.getMem 24 ++ s.getMem 16) (s.getReg .x11) 0 0 ∧ Kept s t :=
  through (run h pc)

end Alias29.U2752.LowerLeaf
