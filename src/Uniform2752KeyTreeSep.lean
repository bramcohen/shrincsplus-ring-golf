import Top2752Retained
import HonestSaltWire

/-!
# Domain separation of the HT3 key tree from the message salts (referee obligation (a))

Statement. Every hash query of the HT3 leaf computation `Top.leaves sk` (the 412 leaves with all
chain marks, `Top2752Leaves`) carries a tag below 2 in the low byte of word 0: `TAG_CIRCUIT = 0`
for the chain steps (`wireF`, `wireFold`, through `stepQuery`) and `TAG_PRF = 1` for the
coefficient requests (`wirePrfHt`, through `coefsM`). A message-salt query
`SaltWire.message s r` has tag 3 in word 0 (`SaltWire.block s 3 …`). So:

* `leaves_sep`: no query in the footprint of `Top.leaves sk` is a `SaltWire.message s r`, for any
  machine state `s`.
* `root_sep`, `cached_sep`: the same for `Top.root S sk` and `Top.cached S sk`, given the named
  input `scanTag : ∀ ts, QAll KeyTag (S.run ts)` (the scan is the held `Top2752Scan` model; its
  queries are the kind-2 pair queries and kind-1 tip packets, both `TAG_CIRCUIT`
  (HypertreeImage2752.md), which this module does not check).

Tools: `KeyTag q` (word-0 tag below 2), `QAll P p` (every query of `p` satisfies `P`, as
`Uniform2754StatusQueries.QAll`, re-proved here to keep the import small), `qall_bind`,
`footprint_of_qall` (`QAll P p` puts the footprint of `liftM p` inside `P`), `keyTag_wireCircuit`,
`keyTag_wirePrf`, `message_not_keyTag`.

Use: with `K := Top.root S sk`, this is the key-tree half of `key_sep` for
`Marks.lostMu lost K μOf μ` (the other half is `lost`'s own `key_sep`).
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

/-- The key-tree tag: the low byte of word 0 is 0 or 1. -/
def KeyTag (q : Query) : Prop := (unpackWord q.2 0).toNat % 256 < 2

/-- Every query `p` can make satisfies `P`. -/
def QAll (P : Query → Prop) {α : Type} (p : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ ∀ v, next v) p

theorem qall_pure (P : Query → Prop) {α : Type} (a : α) :
    QAll P (pure a : OracleComp HashSpec α) := trivial

theorem qall_query (P : Query → Prop) {α : Type} (u : Query)
    (f : BitVec 256 → OracleComp HashSpec α) (hu : P u) (hf : ∀ v, QAll P (f v)) :
    QAll P ((HashSpec.query u : OracleComp HashSpec (BitVec 256)) >>= f) := ⟨hu, hf⟩

theorem qall_bind (P : Query → Prop) {α β : Type} (p : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) (hp : QAll P p) (hf : ∀ a, QAll P (f a)) :
    QAll P (p >>= f) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    rw [pure_bind]
    exact hf a
  | query_bind q k ih =>
    change P q ∧ ∀ v, QAll P (k v) at hp
    rw [bind_assoc]
    exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

theorem qall_map (P : Query → Prop) {α β : Type} (p : OracleComp HashSpec α) (f : α → β)
    (hp : QAll P p) : QAll P (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact qall_bind P p _ hp fun _ => qall_pure P _

/-- The footprint of a program whose queries satisfy `P` lies in `P`. -/
theorem footprint_of_qall (P : Query → Prop) {α : Type} (p : OracleComp HashSpec α)
    (hp : QAll P p) : ∀ q ∈ footprint (liftM p : OracleComp World α), P q := by
  induction p using OracleComp.inductionOn with
  | pure a => intro q hq; simp at hq
  | query_bind u k ih =>
    change P u ∧ ∀ v, QAll P (k v) at hp
    intro q hq
    change q ∈ footprint (liftM (Alias29.Contest.hQuery u >>= k) : OracleComp World α) at hq
    simp only [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_bind] at hq
    change q ∈ footprint ((liftM (World.query (.inr u)) : OracleComp World _) >>=
      fun a => liftM (k a)) at hq
    rcases (Alias29.Contest.mem_footprint_query_inr u _ q).mp hq with e | ⟨v, hv⟩
    · rw [e]; exact hp.1
    · exact ih v (hp.2 v) q hv

attribute [irreducible] QAll

private theorem low_byte (t a b c d e g : Nat) (ht : t < 256) :
    (BitVec.ofNat 64 (t + (a % 16) * 2^8 + (b % 16) * 2^12 + (c % 4096) * 2^16 +
      (d % 32) * 2^28 + (e % 128) * 2^33 + (g % 2^24) * 2^40)).toNat % 256 = t := by
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2^64)]
  omega

theorem keyTag_wireCircuit (kind layer word1 idx1 idx2 step : Nat) (nodes : List Node) :
    KeyTag (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 step nodes) := by
  unfold KeyTag wireCircuit
  rw [query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
  simp only [if_true, packHdr0, TAG_CIRCUIT]
  rw [low_byte 0 _ _ _ _ _ _ (by decide)]
  decide

theorem keyTag_wirePrf (isBgs : Bool) (layer word1 idx1 idx2 : Nat) (sk : BitVec 128) :
    KeyTag (wirePrf isBgs layer word1 idx1 idx2 sk) := by
  unfold KeyTag wirePrf
  rw [query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
  simp only [if_true, packHdr0, TAG_PRF]
  rw [low_byte 1 _ _ _ _ _ _ (by decide)]
  decide

theorem message_not_keyTag (s : RiscvZkvm.Rv64.MachineState) (r : Alias29.Contest.SaltWire.Salt) :
    ¬ KeyTag (Alias29.Contest.SaltWire.message s r) := by
  unfold KeyTag Alias29.Contest.SaltWire.message Alias29.Contest.SaltWire.block
  rw [query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
  show ¬ ((3 : BitVec 64).toNat % 256 < 2)
  decide

theorem keyTag_step (lf c st : Nat) (ends : List Node) (x : Node) :
    KeyTag (stepQuery lf c st ends x) := by
  unfold stepQuery
  split
  · exact keyTag_wireCircuit _ _ _ _ _ _ _
  · exact keyTag_wireCircuit _ _ _ _ _ _ _

theorem qall_chain (lf c : Nat) (ends : List Node) :
    ∀ n st x, QAll KeyTag (chain lf c ends st n x) := by
  intro n
  induction n with
  | zero => intro st x; exact qall_pure _ _
  | succ n ih =>
    intro st x
    exact qall_query _ _ _ (keyTag_step lf c st ends x) fun a =>
      qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _

theorem qall_chains (lf : Nat) (co : List Nat) :
    ∀ k c ends, QAll KeyTag (chains lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends; exact qall_pure _ _
  | succ k ih =>
    intro c ends
    exact qall_bind _ _ _ (qall_chain lf c ends _ _ _) fun _ =>
      qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _

theorem qall_seqM {α : Type} (f : Nat → OracleComp HashSpec α) (hf : ∀ i, QAll KeyTag (f i)) :
    ∀ n i, QAll KeyTag (seqM f n i) := by
  intro n
  induction n with
  | zero => intro i; exact qall_pure _ _
  | succ n ih =>
    intro i
    exact qall_bind _ _ _ (hf i) fun _ => qall_bind _ _ _ (ih _) fun _ => qall_pure _ _

theorem qall_coefs (seed : BitVec 128) (l tree g : Nat) : QAll KeyTag (coefsM seed l tree g) :=
  qall_bind _ _ _ (qall_seqM _ (fun _ => qall_query _ _ _ (keyTag_wirePrf _ _ _ _ _ _)
    fun _ => qall_pure _ _) _ _) fun _ => qall_pure _ _

theorem qall_walk (sk : SecretKey) : ∀ k i co, QAll KeyTag (walk sk k i co) := by
  intro k
  induction k with
  | zero => intro i co; exact qall_pure _ _
  | succ k ih =>
    intro i co
    refine qall_bind _ _ _ ?_ fun _ =>
      qall_bind _ _ _ (qall_chains _ _ _ _ _) fun _ =>
        qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _
    unfold refresh
    split
    · exact qall_coefs _ _ _ _
    · exact qall_pure _ _

theorem qall_leaves (sk : SecretKey) : QAll KeyTag (leaves sk) := qall_walk sk _ _ _

/-- No HT3 leaf query is a message-salt query. -/
theorem leaves_sep (sk : SecretKey) (s : RiscvZkvm.Rv64.MachineState) :
    ∀ q ∈ footprint (liftM (leaves sk) : OracleComp World _),
      q ∉ Set.range (Alias29.Contest.SaltWire.message s) := by
  intro q hq hr
  obtain ⟨r, e⟩ := hr
  have ht := footprint_of_qall KeyTag (leaves sk) (qall_leaves sk) q hq
  rw [← e] at ht
  exact message_not_keyTag s r ht

theorem qall_root (S : Scan) (sk : SecretKey) (scanTag : ∀ ts, QAll KeyTag (S.run ts)) :
    QAll KeyTag (Alias29.U2752.Top.root S sk) :=
  qall_bind _ _ _ (qall_leaves sk) fun _ => qall_map _ _ _ (scanTag _)

theorem qall_cached (S : Scan) (sk : SecretKey) (scanTag : ∀ ts, QAll KeyTag (S.run ts)) :
    QAll KeyTag (Alias29.U2752.Top.cached S sk) :=
  qall_bind _ _ _ (qall_leaves sk) fun _ => qall_map _ _ _ (scanTag _)

/-- The retained top reads no message-salt query, given the scan's tag (named input). -/
theorem root_sep (S : Scan) (sk : SecretKey) (scanTag : ∀ ts, QAll KeyTag (S.run ts))
    (s : RiscvZkvm.Rv64.MachineState) :
    ∀ q ∈ footprint (liftM (Alias29.U2752.Top.root S sk) : OracleComp World _),
      q ∉ Set.range (Alias29.Contest.SaltWire.message s) := by
  intro q hq hr
  obtain ⟨r, e⟩ := hr
  have ht := footprint_of_qall KeyTag (Alias29.U2752.Top.root S sk) (qall_root S sk scanTag) q hq
  rw [← e] at ht
  exact message_not_keyTag s r ht

theorem cached_sep (S : Scan) (sk : SecretKey) (scanTag : ∀ ts, QAll KeyTag (S.run ts))
    (s : RiscvZkvm.Rv64.MachineState) :
    ∀ q ∈ footprint (liftM (Alias29.U2752.Top.cached S sk) : OracleComp World _),
      q ∉ Set.range (Alias29.Contest.SaltWire.message s) := by
  intro q hq hr
  obtain ⟨r, e⟩ := hr
  have ht := footprint_of_qall KeyTag (Alias29.U2752.Top.cached S sk) (qall_cached S sk scanTag) q hq
  rw [← e] at ht
  exact message_not_keyTag s r ht

end Uniform2752.KeyTreeSep
