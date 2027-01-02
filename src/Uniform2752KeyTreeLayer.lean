import Uniform2752KeyTreeSep

/-!
# The key tree's layer field, and the K side of referee obligation (b)

Obligation (b) of the mark conditioning (`Uniform2752GiveUpMarks`): the visit's reads must miss
the footprint of the key tree `K`, which now lies in the base. The tag alone cannot separate them:
the lower trees HT2, HT1, HT0 use the same `TAG_CIRCUIT` and `TAG_PRF` as HT3. The separating field
is the layer nibble of word 0 (`packHdr0`, bits 12 to 15): every query of `Top.leaves sk` has
layer 3 (`wireF 3`, `wireFold 3`, `wirePrfHt 3`).

Statements.
* `KeyWord q`: the low byte of word 0 is below 2 and its layer nibble is 3.
* `keyWord_wireCircuit`, `keyWord_wirePrf`: a circuit or PRF query of layer `l < 16` has
  `KeyWord` exactly when `l = 3`... stated here as: at layer 3 it is a `KeyWord`, and at a layer
  `l < 16`, `l ≠ 3` it is not (`not_keyWord_wireCircuit`, `not_keyWord_wirePrf`).
* `not_keyWord_message`: a message-salt query is not a `KeyWord` (tag 3).
* `qall_leaves_layer`: every query of `Top.leaves sk` is a `KeyWord`; `qall_root_layer`,
  `qall_cached_layer` the same for `Top.root S sk`, `Top.cached S sk` given the named input
  `scanWord : ∀ ts, QAll KeyWord (S.run ts)` (the held scan model).
* `feet_miss_key` (the reduction): if every query of a program `V` is not a `KeyWord` (named
  input: the visit model is blocked by the scan hold), then no query of `V` is in the footprint of
  `Top.root S sk`. With `V := visit salt a p`, this is (b) for every place and stage.
-/

namespace Uniform2752.KeyTreeSep
open ShrincsGolf OracleComp
open Alias29.Contest
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word mkQuery)
open Alias29.Images.FieldTree (Node wireF wireFold wireCircuit wirePrf wirePrfHt packHdr0 coefsM
  seqM TAG_CIRCUIT TAG_PRF)
open Alias29.U2752.Top (Scan Top2752 leaves walk refresh leafMarks chains chain stepQuery triples)
set_option autoImplicit false
set_option maxRecDepth 8000
attribute [local irreducible] footprint

/-- Layer nibble of word 0. -/
def layerOf (q : Query) : Nat := (unpackWord q.2 0).toNat / 2^12 % 16

/-- A key-tree query: tag below 2, layer 3. -/
def KeyWord (q : Query) : Prop := KeyTag q ∧ layerOf q = 3

private theorem layer_field (t a b c d e g : Nat) (ht : t < 256) :
    (BitVec.ofNat 64 (t + (a % 16) * 2^8 + (b % 16) * 2^12 + (c % 4096) * 2^16 +
      (d % 32) * 2^28 + (e % 128) * 2^33 + (g % 2^24) * 2^40)).toNat / 2^12 % 16 = b % 16 := by
  rw [BitVec.toNat_ofNat]
  have hlt : t + (a % 16) * 2^8 + (b % 16) * 2^12 + (c % 4096) * 2^16 +
      (d % 32) * 2^28 + (e % 128) * 2^33 + (g % 2^24) * 2^40 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

theorem layerOf_wireCircuit (kind layer word1 idx1 idx2 step : Nat) (nodes : List Node) :
    layerOf (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 step nodes) = layer % 16 := by
  unfold layerOf wireCircuit
  rw [query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
  simp only [if_true, packHdr0, TAG_CIRCUIT]
  exact layer_field 0 _ _ _ _ _ _ (by decide)

theorem layerOf_wirePrf (isBgs : Bool) (layer word1 idx1 idx2 : Nat) (sk : BitVec 128) :
    layerOf (wirePrf isBgs layer word1 idx1 idx2 sk) = layer % 16 := by
  unfold layerOf wirePrf
  rw [query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
  simp only [if_true, packHdr0, TAG_PRF]
  exact layer_field 1 _ _ _ _ _ _ (by decide)

theorem keyWord_wireCircuit (kind word1 idx1 idx2 step : Nat) (nodes : List Node) :
    KeyWord (wireCircuit 1 (by decide) kind 3 word1 idx1 idx2 step nodes) :=
  ⟨keyTag_wireCircuit _ _ _ _ _ _ _, layerOf_wireCircuit _ _ _ _ _ _ _⟩

theorem keyWord_wirePrf (isBgs : Bool) (word1 idx1 idx2 : Nat) (sk : BitVec 128) :
    KeyWord (wirePrf isBgs 3 word1 idx1 idx2 sk) :=
  ⟨keyTag_wirePrf _ _ _ _ _ _, layerOf_wirePrf _ _ _ _ _ _⟩

theorem not_keyWord_wireCircuit (kind layer word1 idx1 idx2 step : Nat) (nodes : List Node)
    (hl : layer < 16) (h3 : layer ≠ 3) :
    ¬ KeyWord (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 step nodes) := by
  rintro ⟨_, e⟩
  rw [layerOf_wireCircuit, Nat.mod_eq_of_lt hl] at e
  exact h3 e

theorem not_keyWord_wirePrf (isBgs : Bool) (layer word1 idx1 idx2 : Nat) (sk : BitVec 128)
    (hl : layer < 16) (h3 : layer ≠ 3) :
    ¬ KeyWord (wirePrf isBgs layer word1 idx1 idx2 sk) := by
  rintro ⟨_, e⟩
  rw [layerOf_wirePrf, Nat.mod_eq_of_lt hl] at e
  exact h3 e

theorem not_keyWord_message (s : RiscvZkvm.Rv64.MachineState) (r : Alias29.Contest.SaltWire.Salt) :
    ¬ KeyWord (Alias29.Contest.SaltWire.message s r) := fun h => message_not_keyTag s r h.1

theorem keyWord_step (lf c st : Nat) (ends : List Node) (x : Node) :
    KeyWord (stepQuery lf c st ends x) := by
  unfold stepQuery
  split
  · exact keyWord_wireCircuit _ _ _ _ _ _
  · exact keyWord_wireCircuit _ _ _ _ _ _

theorem qall_chain_layer (lf c : Nat) (ends : List Node) :
    ∀ n st x, QAll KeyWord (chain lf c ends st n x) := by
  intro n
  induction n with
  | zero => intro st x; exact qall_pure _ _
  | succ n ih =>
    intro st x
    exact qall_query _ _ _ (keyWord_step lf c st ends x) fun _ =>
      qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _

theorem qall_chains_layer (lf : Nat) (co : List Nat) :
    ∀ k c ends, QAll KeyWord (chains lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends; exact qall_pure _ _
  | succ k ih =>
    intro c ends
    exact qall_bind _ _ _ (qall_chain_layer lf c ends _ _ _) fun _ =>
      qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _

theorem qall_seqM_layer {α : Type} (f : Nat → OracleComp HashSpec α)
    (hf : ∀ i, QAll KeyWord (f i)) : ∀ n i, QAll KeyWord (seqM f n i) := by
  intro n
  induction n with
  | zero => intro i; exact qall_pure _ _
  | succ n ih =>
    intro i
    exact qall_bind _ _ _ (hf i) fun _ => qall_bind _ _ _ (ih _) fun _ => qall_pure _ _

theorem qall_coefs_layer (seed : BitVec 128) (tree g : Nat) : QAll KeyWord (coefsM seed 3 tree g) :=
  qall_bind _ _ _ (qall_seqM_layer _ (fun _ => qall_query _ _ _ (keyWord_wirePrf _ _ _ _ _)
    fun _ => qall_pure _ _) _ _) fun _ => qall_pure _ _

theorem qall_walk_layer (sk : SecretKey) : ∀ k i co, QAll KeyWord (walk sk k i co) := by
  intro k
  induction k with
  | zero => intro i co; exact qall_pure _ _
  | succ k ih =>
    intro i co
    refine qall_bind _ _ _ ?_ fun _ =>
      qall_bind _ _ _ (qall_chains_layer _ _ _ _ _) fun _ =>
        qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _
    unfold refresh
    split
    · exact qall_coefs_layer _ _ _
    · exact qall_pure _ _

theorem qall_leaves_layer (sk : SecretKey) : QAll KeyWord (leaves sk) := qall_walk_layer sk _ _ _

theorem qall_root_layer (S : Scan) (sk : SecretKey) (scanWord : ∀ ts, QAll KeyWord (S.run ts)) :
    QAll KeyWord (Alias29.U2752.Top.root S sk) :=
  qall_bind _ _ _ (qall_leaves_layer sk) fun _ => qall_map _ _ _ (scanWord _)

theorem qall_cached_layer (S : Scan) (sk : SecretKey) (scanWord : ∀ ts, QAll KeyWord (S.run ts)) :
    QAll KeyWord (Alias29.U2752.Top.cached S sk) :=
  qall_bind _ _ _ (qall_leaves_layer sk) fun _ => qall_map _ _ _ (scanWord _)

/-- Obligation (b), K side: a program none of whose queries is a key-tree word reads nothing in
the footprint of the retained top. -/
theorem feet_miss_key {α : Type} (S : Scan) (sk : SecretKey)
    (scanWord : ∀ ts, QAll KeyWord (S.run ts)) (V : OracleComp HashSpec α)
    (hV : QAll (fun q => ¬ KeyWord q) V) :
    ∀ q ∈ footprint (liftM V : OracleComp World α),
      q ∉ footprint (liftM (Alias29.U2752.Top.root S sk) : OracleComp World _) := by
  intro q hq hk
  exact footprint_of_qall _ V hV q hq
    (footprint_of_qall KeyWord (Alias29.U2752.Top.root S sk) (qall_root_layer S sk scanWord) q hk)

end Uniform2752.KeyTreeSep
