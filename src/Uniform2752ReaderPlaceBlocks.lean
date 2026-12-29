import Uniform2752ReaderPlaceLayers
import Uniform2752MaskClasses

/-!
# Physical and normalized blocks agree under the chain placement (R1 / R4)

The rows of the reader are read on the blocks of `layout2752` (`classes2752`): a block cell is
a query with `row2752 q = some a`. Chain steps belong to the common set `G2752` (`inG` of a
`.wotsChain` class), and no cell of `G2752` lies in a block (`hG`; `row_chain` here). The chain placement moves
only chain steps (`placed_off_chain`), so

* `placed_block`: at every block cell the physical table after the chain placement equals the
  normalized table, for every secret, normalized table and block;
* `placed_block_fun`: hence the physical block word at any address is the normalized one.

This is the agreement "the physical block at `a` is the normalized block there" for the chain
placement. The owner change of base, which does move owner block cells on the physical side, is a
separate step.
-/
set_option autoImplicit false
set_option maxRecDepth 40000
set_option linter.constructorNameAsVariable false

namespace Uniform2752.Reader.PlaceBlocks
open ShrincsGolf
open Uniform2752.Reader.PlaceLayers (allSched placed_off_chain)
open Alias29.U2752.MaskClasses (row2752 kindRow htOfKind_G placeOf_G offerAddr2752 offerOf_class)
open Alias29.U2752.OfferClass (offerOf)
open Alias29.U2752.PacketClassifier (classifyQuery PacketKind)

/-- A chain step lies in no block. This is `hG` at a `.wotsChain` class, stated from the classifier
equation, without the membership `q ∈ G2752` (whose whnf unfolds the classifier). -/
theorem row_chain (q : Query) {l t lf c st : ℕ} (hk : classifyQuery q = .wotsChain l t lf c st) :
    row2752 q = none := by
  have ho : offerAddr2752 q = none := by
    cases e : offerOf q with
    | none => simp only [offerAddr2752, e, Option.bind_none]
    | some o =>
      obtain ⟨n, hn⟩ := offerOf_class e
      rw [hk] at hn
      cases hn
  unfold row2752
  rw [hk]
  unfold kindRow
  rw [htOfKind_G (k := .wotsChain l t lf c st) trivial, ho,
    placeOf_G (k := .wotsChain l t lf c st) trivial q]
  rfl

/-- At every block cell the chain placement leaves the table unchanged. -/
theorem placed_block (sk : SecretKey) (y : Query → BitVec 256) (q : Query)
    (a : Uniform2752.Reuse.Mask.Addr) (h : row2752 q = some a) :
    (allSched sk).placeUpTo (allSched sk).n y q = y q :=
  placed_off_chain sk y q fun l t lf c st he => by
    rw [row_chain q he] at h
    cases h

theorem placed_block_fun (sk : SecretKey) (y : Query → BitVec 256) {J : Type} (cells : J → Query)
    (a : Uniform2752.Reuse.Mask.Addr) (h : ∀ j, row2752 (cells j) = some a) :
    (fun j => (allSched sk).placeUpTo (allSched sk).n y (cells j)) = fun j => y (cells j) :=
  funext fun j => placed_block sk y (cells j) a (h j)

#print axioms placed_block
#print axioms placed_block_fun
end Uniform2752.Reader.PlaceBlocks
