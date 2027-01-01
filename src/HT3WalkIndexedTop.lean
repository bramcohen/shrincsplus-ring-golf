import Top2752ScanIndices
import Top2752ScanSep
import Top2752ScanBlocks

/-! Statement and proofs; built by the lead before landing.

Flattening a subtree with distinct node numbers leaves its own entries at the
top node of the layout. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem flatten_top_es : ∀ (S : Shape) (st : St) (H : Heap), Indexed S st →
    S.nodes.Nodup → (flatten S st H S.top).es = st.es
  | .tip j, .tip es, H, _, _ => by simp [Shape.top, flatten, setH, St.es]
  | .tip _, .join _ _ _ _ _, _, h, _ => h.elim
  | .join _ _ _, .tip _, _, h, _ => h.elim
  | .join j sl sr, .join es l r s q, H, _, nd => by
    simp only [Shape.nodes, List.nodup_cons, List.mem_append, not_or] at nd
    simp only [Shape.top, flatten]
    rw [flatten_outside sr r _ j nd.1.2, flatten_outside sl l _ j nd.1.1]
    simp [setH, St.es]

#print axioms flatten_top_es
end Alias29.U2752.Top.Mem
