import SignStoreOwnerTree
import SignLogAppend2752
import WordMem

/-! The failure-log owner setup changes the offer count and three
pairs of record and tag widths. Check the installed instructions,
run every row and reach the original seek sites. -/

namespace Alias29.U2752.SignerLog.OwnerSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3200000

def start : Code := (setup.set 3 0x00119437).set 4 0xc3040413

/-- The modulus load and the trailing header setup stay in place. -/
private def resize (r : Row) (widths : Code) : Row :=
  { r with setup := r.setup.take 1 ++ widths ++ r.setup.drop 5 }

def rows (h : Height) : List Row :=
  match h.rows with
  | root :: a :: b :: c :: rest =>
    root ::
    resize a [0x00060837,0xb4080813,0x0000c8b7,0xf6888893] ::
    resize b [0x00015837,0xa0080813,0x000038b7,0x94088893] ::
    resize c [0x0000a837,0xc4080813,0x000018b7,0x38888893] :: rest
  | rs => rs

theorem code_at (h : Height) :
    CodeAt image h.entry (start ++ (rowsCode (rows h) 1 ++ h.finish)) := by
  cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem valid (h : Height) : rowsValid (rows h) 1 := by
  cases h <;> repeat' first | refine And.intro (by decide) ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,?_⟩ | exact True.intro

theorem costs : (Height.four.cost,Height.five.cost,Height.six.cost) = (802,1576,3119) := by
  decide

shrincs_block beginSetup := symRun {} start 0x1000#64 19

variable {s t : MachineState} {h : Height}

structure Built (h : Height) (s t : MachineState) : Prop where
  seek : Seeking h t
  rowsDone : ∃ v w, RowsTrace (rows h) 1 v w ∧
    v.getReg .x9 = 0x104000 ∧ v.getReg .x13 = 0x101000 ∧ v.getReg .x14 = 0 ∧
    ports v = (0,0x2000,64,0x2040) ∧ ports t = ports w ∧
    t.getReg .x9 = w.getReg .x9 ∧ t.mem = w.mem
  base : t.getReg .x2 = s.getReg .x2
  link : t.getMem 0x100000 = s.getReg .x1
  position : t.getMem 0x100008 = s.getReg .x11
  counter : t.getMem 0x100010 = replaceWord32 (s.getMem 0x100010) 0 1150000
  packet : t.getMem 0x2008 = s.getReg .x11
  keep : ∀ a, OutsideTree a → t.getMem a = s.getMem a

theorem run (pc : s.pc = h.entry) :
    ∃ t, Steps image s h.cost h.cost t ∧ Built h s t := by
  obtain ⟨entry,tail⟩ := splitCodeOn (code_at h)
  obtain ⟨bodyCode,finish⟩ := splitCodeOn tail
  have r := symRun_reloc beginSetup (by decide) entry s pc True.intro
  let v := beginSetup.res.st.toState s (beginSetup.res.pc.eval s + (h.entry - 0x1000#64))
  have vpc : v.pc = h.entry + offset start.length := by cases h <;> rfl
  obtain ⟨w,q,e,g,trace⟩ := rows_run bodyCode (valid h) vpc ⟨rfl,rfl⟩ (by decide)
  have size : (rowsCode (rows h) 1).length = (rowsCode h.rows 1).length := by cases h <;> rfl
  have price : rowsCost (rows h) 1 = rowsCost h.rows 1 := by cases h <;> rfl
  rw [size] at e finish
  rw [price] at q
  obtain ⟨t,u,k,f,regs,ptr,mem⟩ := finish_run (h := h) finish e g.ctrl g.root
  have keep : Fixed v t := g.trans f
  refine ⟨t,(r.trans q).trans u,k,⟨v,w,trace,rfl,rfl,rfl,rfl,regs,ptr,mem⟩,keep.base,?_,?_,?_,?_,?_⟩
  · exact (keep.mem _ (by decide)).trans rfl
  · exact (keep.mem _ (by decide)).trans rfl
  · exact (keep.mem _ (by decide)).trans rfl
  · exact (keep.mem _ (by decide)).trans rfl
  · intro a ha
    refine (keep.mem a ha.2.2).trans ?_
    apply memEval_frame
    simp only [beginSetup.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl) <;> simp only [Addr.eval]
    · exact ha.1
    all_goals rintro rfl; exact absurd ha.2.1 (by decide)

theorem Built.credits (b : Built h s t) :
    t.getWord32 0x100010 = 1150000 ∧ t.getWord32 0x100014 = s.getWord32 0x100014 := by
  change extractWord32 (t.getMem 0x100010) 0 = _ ∧
    extractWord32 (t.getMem 0x100010) 1 = extractWord32 (s.getMem 0x100010) 1
  rw [b.counter]
  exact ⟨(WordMem.extractWord32_replaceWord32_same _ _).1,
    (WordMem.extractWord32_replaceWord32_other _ _).1⟩

theorem Built.log (b : Built h s t) {fs : History Place} (inv : Keys.LogInv fs s) :
    Keys.LogInv fs t := by
  apply inv.frame
  intro i hi
  apply b.keep
  have val : (BitVec.ofNat 64 (0x58200 + 8*i)).toNat = 0x58200 + 8*i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold OutsideTree
  rw [val]
  refine ⟨?_,by omega⟩
  intro eq
  rw [eq,show (0x2008 : Word).toNat = 0x2008 from rfl] at val
  omega

#print axioms run
#print axioms Built.credits
#print axioms Built.log
end Alias29.U2752.SignerLog.OwnerSetup
