import SignRouteTipMatched

/-! From a lower request through the first matched nonroot pair.
Keep the exact costs of the leaf routine, frame construction and
both tip packets, including the two insertions into the lists. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open LowerLeaf (Exact)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

variable {l : Layer} {A : Word → Prop} {old decoded r : MachineState}
  {p : Place} {n b : Nat}

def pairBlocks (l : Layer) := LowerLeaf.All.blocks l + (blocks l + blocks l)

def pairCycles (l : Layer) :=
  4 + LowerLeaf.All.cycleBound l + (36 + 74 * LowerFrames.length l) +
    (18 * LowerFrames.joins l + 6 + drawCycles l + 38 + 45 + drawCycles l + 63)

theorem pair_prices (l : Layer) :
    (pairBlocks l, pairCycles l) = match l with
    | .ht0 => (570413,124931116)
    | .ht1 => (917687,211255363)
    | .ht2 => (570415,124931449) := by
  have hashes := congrArg Prod.fst (LowerLeaf.All.prices l)
  have cycles := congrArg Prod.snd (LowerLeaf.All.prices l)
  change LowerLeaf.All.blocks l = _ at hashes
  change LowerLeaf.All.cycleBound l = _ at cycles
  unfold pairBlocks pairCycles
  rw [hashes,cycles]
  cases l <;> rfl

theorem loaded_pair_exact (h : Hash) (req : Request A old decoded p n b l r)
    (tab : allCounts (Bitmap.mem r)) :
    ∃ u s t z v y x m k c, Exact h r m k c (pairBlocks l) ∧ c ≤ pairCycles l ∧
      Loaded l h r u ∧ TwoTips h l r u s t z v y ∧ PairEntry h l u y x m := by
  obtain ⟨a,go,enter⟩ := LowerFrames.entry req.pc
  rw [req.link] at enter
  obtain ⟨u,i,d,leaves,price,out,loaded⟩ := leaves_exact h req.base enter
  obtain ⟨s,j,e,build,_,setup,pc,node,ready⟩ := LowerFrames.startup out.pc
  have init := Initial.of_ready req tab enter out pc node ready
  obtain ⟨t,down,land⟩ := descend_exact h init
  obtain ⟨z,f,save,fs,saved⟩ := land.save init
  obtain ⟨v,right,next⟩ := saved.next land init
  obtain ⟨y,draw,sibling⟩ := next.reduce_exact saved land init
  have both : TwoTips h l r u s t z v y := ⟨init,land,saved,next,sibling⟩
  obtain ⟨x,m,g,step,gs,pair⟩ := both.pair
  have start := ((Exact.steps go).trans leaves).trans (.steps build)
  have tips := (((down.trans (.steps save)).trans (.steps right)).trans draw).trans (.steps step)
  refine ⟨u,s,t,z,v,y,x,m,_,_,(start.trans tips).price_eq rfl rfl ?_,?_,loaded,both,pair⟩
  · simp only [pairBlocks,Nat.add_zero,Nat.zero_add]
  · unfold pairCycles
    omega

#print axioms pair_prices
#print axioms loaded_pair_exact
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
