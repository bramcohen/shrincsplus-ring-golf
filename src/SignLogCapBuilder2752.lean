import SignLogLeafBuild2752
import SignLowerStartup
import SignMenuRoute2752
import SignLogSlice2752

/-! See docs/reduction/SignLogCapBuilder2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer treePC resultPC)
open Signer.Scan.Attached.Route (Report Request)
open SignerLog (image)
open SignerLog.Scan.PathWindow (Quiet slice slice_at slice_run)
open LowerLeaf.All (blocks)
open Uniform2752.Digest (Place)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def search : Layer → ℕ × ℕ
  | .ht2 => (1530327,664545366)
  | .ht1 => (1293081,600436712)
  | .ht0 => (1296448,618190368)

def rowCost : Layer → ℕ × ℕ
  | .ht2 => (2100738,718329201)
  | .ht1 => (2210764,695328043)
  | .ht0 => (1866859,671974160)

def residual (l : Layer) := LowerLeaf.All.cycleBound l - 130 * blocks l

theorem accounting (l : Layer) :
    blocks l + (search l).1 = (rowCost l).1 ∧
    4 + residual l + (search l).2 + 3082492 = (rowCost l).2 := by
  have p := LowerLeaf.All.prices l
  unfold residual
  cases l <;> simp only [Prod.mk.injEq] at p <;> rw [p.1,p.2] <;> decide

private def launch (l : Layer) : List (BitVec 32) :=
  [0x000b21b7,0x0011b023,0x00b1b423,LowerFrames.choose l 0x6b4000ef 0x724000ef 0x6fc000ef]

variable {l : Layer} {s t : MachineState} {h : Hash} {A : Word → Prop} {p : Place}

theorem enter_quiet {guard : MachineState → Prop} (pc : s.pc = treePC l)
    (safe : ∀ u : MachineState, (treePC l).toNat ≤ u.pc.toNat →
      u.pc.toNat < (treePC l).toNat + 16 → ¬ guard u) :
    ∃ t, Steps image s 4 4 t ∧ Quiet image guard s t 4 ∧
      LowerFrames.Leaf l (s.getReg .x1) s t := by
  have code : CodeAt image (treePC l) (launch l) := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have run : symRun {} (launch l) (treePC l) 4 = some (LowerFrames.enter l) := by
    cases l <;> rfl
  have mem (a : Word) : ((LowerFrames.enter l).toState s).getMem a =
      if a = 0xb2008 then s.getReg .x11 else if a = 0xb2000 then s.getReg .x1 else s.getMem a := rfl
  have sliced : CodeAt (slice (treePC l) (launch l)) (treePC l) (launch l) := by
    cases l <;> exact slice_at (by decide) (by decide) (by decide)
  obtain ⟨steps, quiet⟩ := slice_run code
    (fun u lo hi => safe u lo hi) (symRun_sound run sliced s pc True.intro)
  refine ⟨_,steps,quiet,rfl,rfl,rfl,?_,?_,?_,
    SymState.regsPreserved (st := (LowerFrames.enter l).st) rfl s _⟩
  · rw [mem,if_neg (by decide),if_pos rfl]
  · rw [mem,if_pos rfl]
  · intro a h1 h2
    rw [mem,if_neg h2,if_neg h1]

theorem enter (pc : s.pc = treePC l) :
    ∃ t, Steps image s 4 4 t ∧ LowerFrames.Leaf l (s.getReg .x1) s t := by
  obtain ⟨t, steps, _, entry⟩ := enter_quiet (guard := fun _ => False) pc (fun _ _ _ h => h)
  exact ⟨t, steps, entry⟩

#print axioms enter_quiet

def SearchRun (h : Hash) (A : Word → Prop) (p : Place) (l : Layer) (s : MachineState) : Prop :=
  ∀ u v, LowerFrames.Leaf l (resultPC l) s u → SignerLog.Leaf.Built l h u v →
    ∃ t, Report A p l s t ∧ FixedSegment image h (Eq t) v (search l).1 (search l).2

theorem built {old decoded : MachineState} {n k : ℕ}
    (req : Request A old decoded p n k l s) (h : Hash) :
    ∃ u v, LowerFrames.Leaf l (resultPC l) s u ∧ SignerLog.Leaf.Built l h u v ∧
      FixedSegment image h (Eq v) s (blocks l) (4 + residual l) := by
  obtain ⟨u,run,leaf⟩ := enter req.pc
  rw [req.link] at leaf
  have pc : u.pc = LowerLeaf.base l := by rw [leaf.pc]; cases l <;> rfl
  have sp := (leaf.kept .x2 (by decide)).trans req.base
  obtain ⟨v,tr,k',o,trace,len,cost,out⟩ := SignerLog.Leaf.build h pc sp
  refine ⟨u,v,leaf,out,.steps run (trace.fixed.weaken len.le ?_)⟩
  unfold residual
  omega

theorem report {old decoded : MachineState} {n k : ℕ}
    (req : Request A old decoded p n k l s) (body : SearchRun h A p l s) :
    ∃ t, Report A p l s t ∧
      FixedSegment image h (Eq t) s (rowCost l).1 ((rowCost l).2 - 3082492) := by
  obtain ⟨u,v,entry,out,run⟩ := built req h
  obtain ⟨t,rep,path⟩ := body u v entry out
  obtain ⟨b,o⟩ := accounting l
  refine ⟨t,rep,?_⟩
  rw [← b,← o,Nat.add_sub_cancel]
  exact run.bind fun w eq => by cases eq; exact path

end Alias29.U2752.LogCap
