import Alias29TreeSparseRun
import Alias29TreeSparseErase
import Alias29TreeFull

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base FieldTree
set_option maxRecDepth 4800
set_option maxHeartbeats 250000
noncomputable section

theorem signParts (sk : SecretKey) : Parts (topOps sk fullNode) .sign sk where
  setup := fun _ _ hi _ r d a => prepareGroup fullNode hi r d a
  leaf := by
    intro i t co hi h _ a b
    have stack : StackOK t 160 := by unfold StackOK;rw [h.r2];decide
    have bound : 0xfcfb00+160 ≤ (t.getReg .x2).toNat := by rw [h.r2];decide
    have run := sparseLeaf t a.pc i co coefBufA hi (.inl rfl) b.1 stack bound
      a.layer a.tree a.idx a.output a.len a.width a.coef
    have hlo : 423680 ≤ SparseAt.addr i 0 0 := by clear * -; unfold SparseAt.addr;omega
    have hhi : SparseAt.addr (i+1) 0 0 ≤ Mode.sign.frame := by
      clear * - hi
      change _ ≤ 16736144
      unfold SparseAt.addr;omega
    have res := nodeMap (lo:=SparseAt.addr i 0 0) (hi:=SparseAt.addr (i+1) 0 0)
      (proj:=fun r : Res => r.1.1) h a (.inr hlo) hhi le_rfl run (fun _ _ _ z => ⟨z.1,z.2.1,cost_mono z.2.2.2.2 le_rfl le_rfl⟩)
    rw [Sparse.projection] at res
    exact res

theorem concreteParts (sk : SecretKey) (m : Mode) : Parts (topOps sk fullNode) m sk := by
  cases m
  · exact keyParts sk
  · exact signParts sk

theorem sharedWithSearch {A : Type} {d : Startup.Plan A} {ctx : A → MachineState → Prop}
    {find : List Value → OracleComp HashSpec (Option A)} {sk : SecretKey}
    (sub : ∀ m, Search d ctx m find) (eq : d.root = (topOps sk fullNode).compute find) :
    Shared d ctx sk :=
  shared (concreteParts sk) sub eq

#print axioms signParts
#print axioms sharedWithSearch
end
end Alias29.Images.Tree
