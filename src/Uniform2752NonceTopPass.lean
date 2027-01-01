import Uniform2752NonceTopInstalled
import Uniform2752NonceDirectGate

/-! See ReaderTopPass2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open _root_.Alias29.U2752
open _root_.Alias29.Images.FieldTree (Node wireCircuit TAG_CIRCUIT hiMaskOf)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0)
open ShrincsGolfCandidate.S2795.Wire (query_word)
open Uniform2752.Reader.Program (queryList queryList_cons)
open Uniform2752.KeyTreeSep (QAll)
open DirectGate (Direct)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
attribute [local semireducible] QAll

namespace TopReplay
theorem directCircuit (k w j i st : ℕ) (ns : List Node) (kind : k = 1 ∨ k = 2) :
    Direct (wireCircuit 1 (by decide) k 3 w j i st ns) := by
  obtain ⟨tag,_⟩ := Top.packHdr0_fields TAG_CIRCUIT k 3 j i st (hiMaskOf ns)
  refine ⟨rfl,.inr ?_,(treeCircuit k w j i st ns kind).2⟩
  have low : w0 (wireCircuit 1 (by decide) k 3 w j i st ns) % 256 = 0 := by
    unfold w0 wireCircuit
    rw [query_word 1 le_rfl _ (j := 0) (by decide)]
    simp only [if_true]
    exact tag
  unfold w0 at low
  rw [Physical.word_zero] at low
  omega

theorem directTags : Top.ScanQueries Direct :=
  ⟨fun _ _ _ => directCircuit 1 _ _ _ _ _ (.inl rfl),
   fun _ _ _ => directCircuit 2 _ _ _ _ _ (.inr rfl)⟩

theorem directList {α : Type} (f : OracleComp HashSpec α) (h : Hash)
    (ok : QAll Direct f) : ∀ q ∈ queryList h f, Direct q := by
  induction f using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    change Direct q ∧ ∀ x, QAll Direct (k x) at ok
    rw [queryList_cons]
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ok.1
    · exact ih (h q) (ok.2 _) r hr

theorem passRead (T : Top.Mem.Leaves) (h g : Hash)
    (eq : ∀ q, DirectGate.Direct q → h q = g q) :
    evalWithAnswerFn h (Top.fullPass T) = evalWithAnswerFn g (Top.fullPass T) :=
  evalList (Top.fullPass T) h g fun q mem =>
    eq q (directList (Top.fullPass T) h (Top.scan_queries directTags T) q mem)

#print axioms directCircuit
#print axioms directTags
#print axioms directList
#print axioms passRead
end TopReplay
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
