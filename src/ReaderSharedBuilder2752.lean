import SignLogA5Triples2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Alias29.U2752.LogHeap.Logical (Inputs leaves source)
set_option autoImplicit false

theorem Shared.reindex {l : Layer} {I J : Inputs}
    {t v : MachineState} (left : Shared l I t) (right : Shared l J v)
    (tree : t.getMem 0xb2008 = v.getMem 0xb2008)
    (cells : ∀ f, f < leaves l → ∀ k, k < 9 →
      t.getMem (source f k) = v.getMem (source f k)) :
    ∀ w : MachineState, Shared l J w ↔ Shared l I w := by
  have e := left.1.symm.trans (tree.trans right.1)
  have cmp (f : ℕ) (hf : f < leaves l) (k : ℕ) (hk : k < 9) :=
    (left.2.1 f hf k hk).symm.trans ((cells f hf k hk).trans (right.2.1 f hf k hk))
  intro w
  constructor
  · intro h
    exact ⟨h.1.trans e.symm,fun f hf k hk =>
      (h.2.1 f hf k hk).trans (cmp f hf k hk).symm,left.2.2⟩
  · intro h
    exact ⟨h.1.trans e,fun f hf k hk =>
      (h.2.1 f hf k hk).trans (cmp f hf k hk),right.2.2⟩

#print axioms Shared.reindex
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
