import ReaderChainU2752

/-!
# The upper cells by packet class (VacuityAudit7_2752.md §2.3, piece 2, the non-chain cells)

`IsUpper k` holds for the packet classes of the upper data:
- chain steps;
- first and second leaf calls;
- hypertree Merkle joins;
- judge offers at layers 1–3;
- the public-key merge and repeats.

`upperCells` is every one-block query of an upper class.

* `upper_low`: an upper-class query is a one-block query with low byte 0 or 4.
* `upper_shape`, `upper_not231`: so every upper cell has `Shape`, and no upper cell has low byte
  231.  These are the `UpShape` premise of `upShape_withChain` (with `U0.cells ⊆ upperCells`) and
  the upper premise of `fams4_disj`.
* `chain_upper`: the chain classes are upper, so `chainCells ⊆ upperCells`.
* `upper_disj_of_class`: recorded cells of non-upper classes are not upper cells.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)





variable {sz : Sizes} {K : Type}

open Uniform2752.Reader.PlaceLayers (cls clsK)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords PacketKind)

-- Keep elaboration from evaluating the classifiers on open queries.
attribute [local irreducible] Alias29.U2752.PacketClassifier.classifyQuery
  Uniform2752.Reader.PlaceLayers.cls

/-- The packet classes of the upper data. -/
def IsUpper : PacketKind → Prop
  | .wotsChain _ _ _ _ _ => True
  | .htLeafFirst _ _ _ => True
  | .htLeafAgain _ _ _ => True
  | .htMerkle _ _ _ _ _ => True
  | .offer l => l ≠ 0
  | .pkMerge => True
  | .pkRepeat0 => True
  | .pkRepeat1 => True
  | _ => False

/-- Every one-block query of an upper class. -/
def upperCells : Finset Query :=
  Alias29.U2754.Images.Bank.book.filter fun q => IsUpper (classifyQuery q)

theorem words_low {w0 w1 : ℕ} (h : IsUpper (classifyWords w0 w1)) : w0 % 256 = 0 ∨ w0 % 256 = 4 := by
  by_contra hne
  unfold classifyWords at h
  dsimp only at h
  rw [if_neg (show ¬ (w0 % 256 = 0) from fun e => hne (Or.inl e))] at h
  rw [if_neg (show ¬ (w0 % 256 = 4) from fun e => hne (Or.inr e))] at h
  split at h
  · split at h <;> (try split at h) <;> (try split at h) <;> exact h
  · split at h <;> exact h

theorem upper_low {q : Query} (hk : IsUpper (classifyQuery q)) :
    q.1 = 0 ∧ ((unpackWord q.2 0).toNat % 256 = 0 ∨ (unpackWord q.2 0).toNat % 256 = 4) := by
  have nf : ¬ (classifyQuery q = .framed ∨ classifyQuery q = .other) := by
    rintro (h | h) <;> rw [h] at hk <;> exact hk
  obtain ⟨h0, e⟩ := kind_words nf
  rw [e] at hk
  exact ⟨h0, words_low hk⟩

theorem upper_mem {q : Query} (hk : IsUpper (classifyQuery q)) : q ∈ upperCells :=
  Finset.mem_filter.mpr ⟨Alias29.U2754.Images.Bank.included (upper_low hk).1, hk⟩

theorem upper_low' {q : Query} (hq : q ∈ upperCells) :
    q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 := by
  have h := (upper_low (Finset.mem_filter.mp hq).2).2
  rw [low_word0] at h
  exact h

theorem upper_shape {q : Query} (hq : q ∈ upperCells) : Shape q := by
  have h := upper_low' hq
  exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)

theorem upper_not231 {q : Query} (hq : q ∈ upperCells) : q.2.toNat % 256 ≠ 231 := by
  have h := upper_low' hq
  omega

theorem chain_upper {q : Query} (h : (cls q).isSome) : IsUpper (classifyQuery q) := by
  obtain ⟨l, t, lf, c, st, e⟩ := cls_kind h
  rw [e]
  trivial

theorem chainCells_sub : chainCells ⊆ upperCells := fun q hq =>
  upper_mem (chain_upper (Finset.mem_filter.mp hq).2)

/-- Recorded cells of non-upper classes are not upper cells. -/
theorem upper_disj_of_class (R : RData) (hR : ∀ q ∈ R.cells, ¬ IsUpper (classifyQuery q)) :
    ∀ q ∈ R.cells, q ∉ upperCells := fun q hq hu => hR q hq (Finset.mem_filter.mp hu).2

/-- `UpShape` and the low-byte premise of `fams4_disj` for upper data inside the upper classes. -/
theorem withChain_upper (U0 : UData sz) (sk : SecretKey) (T y : Query → BitVec 256)
    (h0 : U0.cells ⊆ upperCells) :
    UpShape (withChain U0 sk T y) ∧ ∀ q ∈ (withChain U0 sk T y).cells, q.2.toNat % 256 ≠ 231 := by
  have sub : (withChain U0 sk T y).cells ⊆ upperCells := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact chainCells_sub h
    · exact h0 h
  exact ⟨fun q hq => upper_shape (sub hq), fun q hq => upper_not231 (sub hq)⟩

#print axioms upper_low
#print axioms upper_shape
#print axioms withChain_upper
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
