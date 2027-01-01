import SignLogA5Triples2752

/-! Entry 53 (census 9.2.1): reindexing Shared builder outputs across two runs.
See docs/reduction/SharedBuilder2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer treePC resultPC)
open Alias29.U2752.LogHeap.Logical (Inputs leaves source)
open LowerLeaf (seedWords)
open Uniform2752.Reuse.Mask (Addr)
open Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem Ready2752.SharedReindex.checked
    {l : Layer} {I J : Inputs}
    {t v : MachineState} (left : Shared l I t) (right : Shared l J v)
    (tree : t.getMem 0xb2008 = v.getMem 0xb2008)
    (cells : ∀ f, f < leaves l → ∀ k, k < 9 →
      t.getMem (source f k) = v.getMem (source f k)) :
    ∀ w : MachineState, Shared l J w ↔ Shared l I w := by
  have E : I.tree = J.tree := left.1.symm.trans (tree.trans right.1)
  have C : ∀ f, f < leaves l → ∀ k, k < 9 → I.triple f k = J.triple f k :=
    fun f hf k hk =>
      (left.2.1 f hf k hk).symm.trans ((cells f hf k hk).trans (right.2.1 f hf k hk))
  intro w
  exact
    ⟨fun h =>
      ⟨h.1.trans E.symm,
       fun f hf k hk => (h.2.1 f hf k hk).trans (C f hf k hk).symm,
       left.2.2⟩,
     fun h =>
      ⟨h.1.trans E,
       fun f hf k hk => (h.2.1 f hf k hk).trans (C f hf k hk),
       right.2.2⟩⟩

#print axioms Ready2752.SharedReindex.checked
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
