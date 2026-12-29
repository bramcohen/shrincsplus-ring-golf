import ReaderKeyFree2752
import Uniform2752CoupledUpper
import Uniform2754ImagesDomain

/-!
# The chain part of the upper data (VacuityAudit7_2752.md §2.3, piece 2)

`withChain U0 sk T y` is upper data whose chain cells are the `PlaceLayers` classes:

* `cells := chainCells ∪ U0.cells`, where `chainCells` is every one-block query with a chain class
  (`Bank.book.filter`);
* `chain q := (cls q).isSome`;
* `phys q := ∃ k < total, q = (allSched sk).tp k T` (the true packets against the table `T`);
* `W q := y ((allSched sk).d0 k)` at a cell of class `k`, and `U0.W q` off the chain classes.

The other fields (the fixed part, availability and live labels) are those of `U0`.

* `chain_shape`, `cls_shape`: a chain query is a one-block query with low byte 0, so it has the
  non-deep, non-form `Shape`.  Hence `upShape_withChain`: `UpShape` holds whenever every cell of
  `U0` has `Shape`.
* `chain_mem`: every chain-classified query is an upper cell, so the third conjunct of `Place`
  never constrains it.
* `chain_word`: the upper-chain case of `TableWord`.  If `T` agrees with the chain placement
  `Tc = (allSched sk).placeUpTo total y` on chain cells and at the coefficient requests, then
  `T q = W q` at every prescribed chain cell.  This uses `tp_free` and `all_placed`.
* `chain_free`: the chain part is the same for every key.  `phys` and `W` agree between two keys
  on tables in the agreement of `ReaderKeyFree2752`.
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

open Uniform2752.Reader.PlaceLayers (cls clsK allSched allSched_cls all_placed)
open Uniform2752.Reader.KeyFree (Agree PrfAgree tp_free d0_free tp_placed_free)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords PacketKind)

/-- Every one-block query with a chain class. -/
def chainCells : Finset Query :=
  Alias29.U2754.Images.Bank.book.filter fun q => (cls q).isSome

/-- The chain part of `phys`. -/
@[irreducible] def chainPhys (sk : SecretKey) (T : Query → BitVec 256) (q : Query) : Prop :=
  ∃ k < Uniform2752.Reader.PlaceLayers.total, q = (allSched sk).tp k T

/-- The chain part of `W`. -/
@[irreducible] def chainW (U0 : UData sz) (sk : SecretKey) (y : Query → BitVec 256) (q : Query) : BitVec 256 :=
  (cls q).elim (U0.W q) fun k => y ((allSched sk).d0 k)

/-- Upper data whose chain part is the chain placement of key `sk` against the table `T`. -/
def withChain (U0 : UData sz) (sk : SecretKey) (T y : Query → BitVec 256) : UData sz where
  cells := chainCells ∪ U0.cells
  chain q := (cls q).isSome
  fixedP := U0.fixedP
  phys := chainPhys sk T
  W := chainW U0 sk y
  uavail := U0.uavail
  liveOp := U0.liveOp
  liveLab := U0.liveLab

theorem withChain_phys (U0 : UData sz) (sk : SecretKey) (T y : Query → BitVec 256) (q : Query) :
    (withChain U0 sk T y).phys q = chainPhys sk T q :=
  rfl

theorem withChain_W (U0 : UData sz) (sk : SecretKey) (T y : Query → BitVec 256) (q : Query) :
    (withChain U0 sk T y).W q = chainW U0 sk y q :=
  rfl

theorem low_word0 {n : ℕ} (v : BitVec n) : (unpackWord v 0).toNat % 256 = v.toNat % 256 := by
  simp only [unpackWord, BitVec.extractLsb'_toNat, Nat.mul_zero, Nat.shiftRight_zero]
  exact Nat.mod_mod_of_dvd _ (by norm_num)

/-- A query that is neither framed nor `other` is one block, classified by its first two words. -/
theorem kind_words {q : Query}
    (h : ¬ (classifyQuery q = .framed ∨ classifyQuery q = .other)) :
    q.1 = 0 ∧ classifyQuery q = classifyWords (unpackWord q.2 0).toNat (unpackWord q.2 1).toNat := by
  by_cases hf : (frame q).isSome = true
  · exfalso
    apply h
    left
    unfold classifyQuery
    rw [if_pos hf]
  · by_cases h0 : q.1 ≠ 0
    · exfalso
      apply h
      right
      unfold classifyQuery
      rw [if_neg hf, if_pos h0]
    · refine ⟨not_not.mp h0, ?_⟩
      unfold classifyQuery
      rw [if_neg hf, if_neg h0]

theorem words_chain {w0 w1 l t lf c st : ℕ} (h : classifyWords w0 w1 = .wotsChain l t lf c st) :
    w0 % 256 = 0 := by
  by_contra hne
  unfold classifyWords at h
  dsimp only at h
  rw [if_neg (show ¬ (w0 % 256 = 0) from hne)] at h
  split at h
  · split at h <;> (try split at h) <;> (try split at h) <;> cases h
  · split at h <;> (try split at h) <;> cases h

theorem chain_shape {q : Query} {l t lf c st : ℕ} (e : classifyQuery q = .wotsChain l t lf c st) :
    q.1 = 0 ∧ (unpackWord q.2 0).toNat % 256 = 0 := by
  have nf : ¬ (classifyQuery q = .framed ∨ classifyQuery q = .other) := by
    rintro (h | h) <;> rw [h] at e <;> cases e
  obtain ⟨h0, e'⟩ := kind_words nf
  rw [e'] at e
  exact ⟨h0, words_chain e⟩

theorem cls_kind {q : Query} (h : (cls q).isSome) :
    ∃ l t lf c st, classifyQuery q = .wotsChain l t lf c st := by
  unfold cls at h
  generalize classifyQuery q = kk at h ⊢
  cases kk <;> first | exact ⟨_, _, _, _, _, rfl⟩ | simp [clsK] at h

/-- A chain query is neither a deep cell nor a form. -/
theorem cls_shape {q : Query} (h : (cls q).isSome) : Shape q := by
  obtain ⟨l, t, lf, c, st, e⟩ := cls_kind h
  have h2 := (chain_shape e).2
  rw [low_word0] at h2
  exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)

theorem chain_mem (U0 : UData sz) (sk : SecretKey) (T y : Query → BitVec 256) {q : Query}
    (h : (cls q).isSome) : q ∈ (withChain U0 sk T y).cells := by
  obtain ⟨l, t, lf, c, st, e⟩ := cls_kind h
  refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, h⟩)
  exact Alias29.U2754.Images.Bank.included (chain_shape e).1

theorem upShape_withChain (U0 : UData sz) (sk : SecretKey) (T y : Query → BitVec 256)
    (h0 : ∀ q ∈ U0.cells, Shape q) : UpShape (withChain U0 sk T y) := by
  intro q hq
  rcases Finset.mem_union.mp hq with h | h
  · exact cls_shape (Finset.mem_filter.mp h).2
  · exact h0 q h

/-- The upper-chain case of `TableWord`. -/
theorem chain_word (U0 : UData sz) (sk : SecretKey) (y T : Query → BitVec 256)
    (ha : Agree T ((allSched sk).placeUpTo Uniform2752.Reader.PlaceLayers.total y))
    (hp : PrfAgree sk sk T ((allSched sk).placeUpTo Uniform2752.Reader.PlaceLayers.total y))
    (q : Query) (hc : (withChain U0 sk T y).chain q) (ps : (withChain U0 sk T y).Presc q) :
    T q = (withChain U0 sk T y).W q := by
  have ph : (withChain U0 sk T y).phys q := by
    unfold UData.Presc at ps
    rwa [if_pos hc] at ps
  rw [withChain_phys, chainPhys] at ph
  obtain ⟨k, hk0, hq⟩ := ph
  have hk : k < (allSched sk).n := by
    rw [Uniform2752.Reader.PlaceLayers.allSched_n]; exact hk0
  have hcl : cls ((allSched sk).tp k T) = some k := by
    have := (allSched sk).htp k hk T
    rwa [allSched_cls] at this
  rw [← hq] at hcl
  rw [withChain_W]
  unfold chainW
  rw [hcl]
  show T q = y ((allSched sk).d0 k)
  rw [hq]
  set Tc := (allSched sk).placeUpTo Uniform2752.Reader.PlaceLayers.total y with hTc
  rw [tp_free sk sk T Tc ha hp k]
  have hcl' : cls ((allSched sk).tp k Tc) = some k := by
    have := (allSched sk).htp k hk Tc
    rwa [allSched_cls] at this
  rw [ha ((allSched sk).tp k Tc) (by rw [hcl']; rfl)]
  have h := all_placed sk y k hk0
  rw [Uniform2752.Reader.PlaceLayers.allSched_n] at h
  exact h

theorem chainW_free (U0 : UData sz) (sk sk' : SecretKey) (y : Query → BitVec 256) (q : Query) :
    chainW U0 sk y q = chainW U0 sk' y q := by
  have e : (fun k => y ((allSched sk).d0 k)) = (fun k => y ((allSched sk').d0 k)) :=
    funext fun k => by rw [d0_free sk sk' k]
  unfold chainW
  rw [e]

/-- The chain part does not depend on the key. -/
theorem chain_free (U0 : UData sz) (sk sk' : SecretKey) (y y' : Query → BitVec 256)
    (ha : Agree y y') (hp : PrfAgree sk sk' y y') :
    (withChain U0 sk ((allSched sk).placeUpTo Uniform2752.Reader.PlaceLayers.total y) y).phys =
      (withChain U0 sk' ((allSched sk').placeUpTo Uniform2752.Reader.PlaceLayers.total y')
        y).phys ∧
    (withChain U0 sk ((allSched sk).placeUpTo Uniform2752.Reader.PlaceLayers.total y) y).W =
      (withChain U0 sk' ((allSched sk').placeUpTo Uniform2752.Reader.PlaceLayers.total y')
        y).W := by
  refine ⟨?_, ?_⟩
  · funext q
    rw [withChain_phys, withChain_phys, chainPhys, chainPhys]
    simp only [tp_placed_free sk sk' y y' ha hp]
  · funext q
    rw [withChain_W, withChain_W]
    exact chainW_free U0 sk sk' y q

#print axioms cls_shape
#print axioms chain_mem
#print axioms upShape_withChain
#print axioms chain_word
#print axioms chain_free
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
