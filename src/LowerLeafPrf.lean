import LowerLeafCall

/-! Fixed-answer execution through all PRF calls and the coefficient
initialization for any valid HT0, HT1 or HT2 group. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Dp
open Signer.Scan.Attached (Layer)
open TreeLeaf (dst Answer prfClob initBlock)
open LeafMark (Runs)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1100000

variable {l : Layer} {s t : MachineState} {seed : BitVec 128} {tree : Word} {g j n : Nat}

structure Collected (h : Hash) (l : Layer) (s t : MachineState) (seed : BitVec 128)
    (tree : Word) (g j n : Nat) : Prop where
  pc : t.pc = prf l + 24
  out : t.getReg .x12 = dst (j+n)
  regs : RegsPreserved prfClob s t
  data : ∀ i < n, Answer t (j+i) (reply h l seed tree g (j+i))
  frame : CallFrame s t j n

theorem collect_exact (h : Hash) (c : Before l s seed tree g j n) (hj : j+n ≤ 13) :
    ∃ t, Exact h s t (6*n) (135*n) n ∧ Collected h l s t seed tree g j n := by
  induction n generalizing j s with
  | zero =>
    rw [Before,if_pos rfl] at c
    refine ⟨s,Exact.steps (.refl s),c.1,c.2,RegsPreserved.refl _ _,?_,fun _ _ _ => rfl⟩
    intro i hi
    omega
  | succ n ih =>
    rw [Before,if_neg (by omega)] at c
    obtain ⟨u,r,head,regs,ans,frame⟩ := turn_exact h c (by omega)
    obtain ⟨t,q,rest⟩ := ih head (by omega)
    refine ⟨t,Exact.price_eq (Exact.trans r q) (by omega) (by omega) (by omega),rest.pc,?_,
      regs.trans rest.regs (fun _ h => h) (fun _ h => h),?_,?_⟩
    · rw [rest.out,show j+1+n = j+(n+1) by omega]
    · rintro (_|i) hi
      · intro w hw
        refine (rest.frame _ ?_ ?_).trans (ans w hw)
        · have neq : BitVec.ofNat 64 (0x4000 + 32*(j+0) + 8*w) ≠ BitVec.ofNat 64 0x2000 :=
            ofNat_ne (by omega) (by omega) (by omega)
          exact neq
        · rw [bv_ofNat_toNat_of_lt (by omega)]
          omega
      · rw [show j+(i+1) = j+1+i by omega]
        exact rest.data i (by omega)
    · intro z hz away
      exact (rest.frame z hz (by omega)).trans (frame z hz (by omega))

theorem collect (h : Hash) (c : Before l s seed tree g j n) (hj : j+n ≤ 13) :
    ∃ t, Runs .sign h s t (6*n) (135*n) n ∧ Collected h l s t seed tree g j n := by
  obtain ⟨t,r,result⟩ := collect_exact h c hj
  exact ⟨t,r.runs,result⟩

/-- First coefficient loop head, with the exact answer in each slot. -/
structure Coefficients (h : Hash) (l : Layer) (t : MachineState) (seed : BitVec 128)
    (tree : Word) (g : Nat) : Prop where
  pc : t.pc = coefficient l
  triples : t.getReg .x3 = BitVec.ofNat 64 (0x80000 + 72*(12*g))
  leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g)
  zero : t.getReg .x5 = 0
  leaves : t.getReg .x7 = BitVec.ofNat 64 (size l g)
  coefs : t.getReg .x8 = 0x5000
  src : t.getReg .x10 = 0x2000
  bytes : t.getReg .x11 = 64
  stop : t.getReg .x12 = dst (calls l g)
  middle : t.getReg .x17 = 0
  high : t.getReg .x18 = 0
  radix : t.getReg .x19 = 0x100000000
  divisor : t.getReg .x26 = 131
  position : t.getReg .x27 = 0
  answers : t.getReg .x29 = 0x4000
  digits : t.getReg .x30 = BitVec.ofNat 64 (2*size l g + 1)
  index : t.getMem 0x2008 = tree
  data : ∀ i < calls l g, Answer t i (reply h l seed tree g i)

structure Preserved (l : Layer) (s t : MachineState) (g : Nat) : Prop where
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  frame : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) →
    (a.toNat < 0x4000 ∨ 0x4000 + 32*calls l g ≤ a.toNat) → t.getMem a = s.getMem a

def prfSteps (l : Layer) (g : Nat) := 17 + capped l g + setupLen l + 6*calls l g
def prfCycles (l : Layer) (g : Nat) := 23 + capped l g + setupLen l + 135*calls l g

private theorem keep_answer {a : BitVec 256} (q : Answer s j a)
    (mem : ∀ p, t.getMem p = s.getMem p) : Answer t j a :=
  fun i hi => (mem _).trans (q i hi)

theorem run_group_exact (h : Hash) (ready : Ready l s g tree) (hg : g < groups l)
    (sk : TreeLeaf.Seed s seed) :
    ∃ t, Exact h s t (prfSteps l g) (prfCycles l g) (calls l g) ∧
      Coefficients h l t seed tree g ∧ Preserved l s t g := by
  obtain ⟨u,setup,prepared⟩ := setup_run ready hg sk
  have before : Before l u seed tree g 0 (calls l g) := prepared.call
  obtain ⟨v,r,result⟩ := collect_exact h before (by unfold calls size; omega)
  have init := symRun_reloc initBlock rfl (CodeAt.sub (remaining_at l) 6 8 (by decide)) v result.pc trivial
  have x7 := (result.regs .x7 (by decide)).trans prepared.length
  have regs : RegsPreserved TreeLeaf.setupClob s v :=
    prepared.regs.trans result.regs (fun _ h => h) (by decide)
  have index : v.getMem 0x2008 = tree :=
    (result.frame _ (by decide) (Or.inl (by decide))).trans prepared.call.packet.index
  have stop := result.out
  rw [Nat.zero_add] at stop
  have data : ∀ i < calls l g, Answer v i (reply h l seed tree g i) := by
    intro i hi
    have q := result.data i hi
    rw [Nat.zero_add] at q
    exact q
  have initRun : Steps Signer.image v 8 8 _ := init
  have all := Exact.trans (Exact.trans (Exact.steps setup) r) (Exact.steps initRun)
  refine ⟨_,Exact.price_eq all (by unfold prfSteps; omega) (by unfold prfCycles; omega)
    (by omega),⟨bv_reloc_off (prf l) 24 4128 56 rfl,
    (regs .x3 (by decide)).trans ready.dst,(regs .x4 (by decide)).trans ready.leaf,
    (regs .x5 (by decide)).trans ready.zero,x7,rfl,
    (regs .x10 (by decide)).trans ready.src,(regs .x11 (by decide)).trans ready.bytes,
    stop,rfl,rfl,rfl,(regs .x26 (by decide)).trans ready.divisor,
    (result.regs .x27 (by decide)).trans prepared.position,rfl,?_,index,fun j hj => keep_answer (data j hj) (fun _ => rfl)⟩,
    regs .x1 (by decide),regs .x2 (by decide),?_⟩
  · change (v.getReg .x7 <<< (1 : Nat)) + 1#64 = _
    rw [x7,bv_shl_ofNat_eq _ _ (by decide) (by unfold size; omega),
      Nat.mul_comm,show 2 ^ 1 = 2 by decide,bv_ofNat_add]
  · intro a lo hi
    refine (result.frame a ?_ ?_).trans (prepared.mem a (by omega))
    · rintro rfl
      exact absurd lo (by decide)
    · simpa using hi

theorem run_group (h : Hash) (ready : Ready l s g tree) (hg : g < groups l)
    (sk : TreeLeaf.Seed s seed) :
    ∃ t, Runs .sign h s t (prfSteps l g) (prfCycles l g) (calls l g) ∧
      Coefficients h l t seed tree g ∧ Preserved l s t g := by
  obtain ⟨t,r,result⟩ := run_group_exact h ready hg sk
  exact ⟨t,r.runs,result⟩

/-- Actual entry through coefficient setup, for any initial tree and key. -/
theorem run (h : Hash) (pc : s.pc = base l) :
    ∃ t, Runs .sign h s t (7+prfSteps l 0) (7+prfCycles l 0) (calls l 0) ∧
      Coefficients h l t (s.getMem 24 ++ s.getMem 16) (s.getReg .x11) 0 ∧ Preserved l s t 0 := by
  obtain ⟨u,first,ready,regs,mem⟩ := start pc
  have sk : TreeLeaf.Seed u (s.getMem 24 ++ s.getMem 16) :=
    TreeLeaf.Seed.of_words (by rw [mem _ (by decide),mem _ (by decide)])
  obtain ⟨t,r,q,p⟩ := run_group h ready (by cases l <;> decide) sk
  refine ⟨t,LeafAll.price_eq (LeafAll.join (LeafAll.steps (m := .sign) first) r) rfl rfl (Nat.zero_add _),q,
    p.link.trans (regs _ (by decide)),p.stack.trans (regs _ (by decide)),?_⟩
  intro a lo hi
  exact (p.frame a lo hi).trans (mem _ (by rintro rfl; exact absurd lo (by decide)))

end Alias29.U2752.LowerLeaf
