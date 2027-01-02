import SignLogCapMomentFirstBlock2752

/-! FirstCutSetup2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Uniform2752.Asked (calls)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
variable {D : Finset Query}

private theorem entry_code_at :
    CodeAt image 0x1000 (Signer.Entry.callCode ++ [0x00051463,0x3580006f]) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl


theorem initial_segment (sk : SecretKey) (x : Sample D) :
    ∃ o, FixedSegment image (hashOf x) (readyOf sub sk (treeK sk) (markK sk) x 0 0)
      (entryOf sub sk x) (listBlocks (calls (hashOf x) (topTree sk)) + 1) o := by
  let z := entryOf sub sk x
  let h := hashOf x
  obtain ⟨t,n,_,same,_,path,pack⟩ := top_call_trace sk x.1 h
  have eq : t = treeK sk x := same.trans (keyed_top_state sk x).symm
  have packed : PackedTopBack z (treeK sk x) (markK sk x) t := by
    rw [← eq, markK_eq]
    exact pack
  obtain ⟨o,top⟩ := fixed_of_ordered_path (P := PackedTopBack z (treeK sk x) (markK sk x))
    path.live path.observed path.trace packed
  have code : CodeAt image 0x1000 Signer.Entry.callCode := CodeAt.sub entry_code_at 0 4 (by decide)
  have run : Steps image z 4 4 (Signer.Entry.treeState z) :=
    symRun_sound Signer.Entry.setup code _ (initialState_pc _ _ _) True.intro
  exact ⟨4 + (o + 55530),.steps run (top.bind (b' := 1) (o' := 55530)
    fun _ d => top_exit (x := (sk,x.1)) h d)⟩

#print axioms initial_segment

end
end Alias29.U2752.LogCap.Price
