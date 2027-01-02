import SignLogCapMomentCutClass2752
import Alias29TreeQueryFootprint
import Uniform2752AskedFootprint

/-! # The keygen computation reads no scan coordinate (`hkey` of `cut_hinv`)

See docs/reduction/SignLogCapMomentKey2752.md (g6r7). A keygen computation all of whose packets
have tag below 2 (`TreeQuery.Tree`) never calls a scan query, which has the message tag 3.

* `index_mem_message`: the scan query is a message query.
* `hkey_of_tree`: `TreeQuery.Tree top` gives the `hkey` input of `cut_hinv` for every cut and
  table. The `Tree` proof for the concrete keygen tree is a separate input.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (image sub)
set_option autoImplicit false

theorem index_mem_message (z : MachineState) (h : Hash) (i : ℕ) :
    SaltWire.index z h i ∈ Set.range (SaltWire.message z) := by
  unfold SaltWire.index
  rw [SaltWire.stream_eq]
  exact ⟨_, rfl⟩

/-- **`hkey`** from a tag-below-2 keygen computation. -/
theorem hkey_of_tree {D : Finset Query} (sk : SecretKey) {α : Type} {top : OracleComp HashSpec α}
    (run : Alias29.U2752.TreeQuery.Tree top) (m : Message) (i : ℕ) :
    ∀ g : D → BitVec 256, scanQuery sub sk i ((m, g) : Sample D) ∉ keyRead top ((m, g) : Sample D) := by
  intro g hmem
  have hf := Uniform2752.Asked.calls_subset_footprint _ top _ hmem
  exact Alias29.U2752.TreeQuery.separate (entryOf sub sk ((m, g) : Sample D)) run _ hf
    (index_mem_message _ _ i)

#print axioms index_mem_message
#print axioms hkey_of_tree

end Alias29.U2752.LogCap.Price
