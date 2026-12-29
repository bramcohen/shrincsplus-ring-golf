import Uniform2752ReaderPlaceLayers

/-!
# Composing the chain placement with the other placement stages (audit 7 §2.3 piece 1)

The physical table of ReaderMixture §2 is built in stages: the installed PRF answers first, then
the chain placement `(allSched sk).placeUpTo`, then the remaining stages (upper non-chain and key
cells, deep representatives, owner prescriptions and change of base, salt seeds, background). This
file proves that any later stage that leaves the chain steps and the PRF requests alone keeps the
chain identity.

* `queryList_congr`: a program asks the same queries against two tables that agree on every query
  it asks.
* `Asked q`: `q` is a chain step (`cls q` is some class) or a PRF request (`classifyQuery q = .prf`).
  `ap_all`: every query `allTrees sk` asks, against any table, is `Asked`.
* `compose_tp`: if a stage `g` fixes every `Asked` cell, then the true packets against
  `g X` and against `X` coincide.
* `compose_placed`: hence with `T := g ((allSched sk).placeUpTo n y)`,
  `T ((allSched sk).tp k T) = y ((allSched sk).d0 k)` for every `k < total`. Taking `y` to be the
  table that already carries the installed PRF answers gives the staging order of the audit.
* `asked_shape`: an `Asked` query is unframed, has one block, and has word-0 tag `0` with kind `0`
  (a chain step) or tag `1` (a PRF request). Every other stage acts on tags `2`, `4` or `231`, on
  tag `0` with kind `1, 2, 5, 6, 9`, on the pk merge and repeat words, or on framed queries, so it
  fixes every `Asked` cell: the tag/kind disjointness.
-/
set_option autoImplicit false
set_option maxRecDepth 8000

namespace Uniform2752.Reader.PlaceCompose
open ShrincsGolf OracleComp
open Uniform2752.Reader.Program
open Uniform2752.Reader.Schedule
open Uniform2752.Reader.PlaceLayers
open Alias29.Images.FieldTree (Node coefsM seqM wirePrfHt chainNodeOf startOf)
open Alias29.Images.Tree (seed128 htN)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords PacketKind)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)

/-! ### A program depends only on the answers to the queries it asks -/

theorem queryList_congr {β : Type} (p : OracleComp HashSpec β) :
    ∀ x x' : Query → BitVec 256, (∀ q ∈ queryList x p, x q = x' q) →
      queryList x' p = queryList x p := by
  induction p using OracleComp.inductionOn with
  | pure b => intro _ _ _; rfl
  | query_bind q f ih =>
    intro x x' h
    rw [queryList_cons] at h ⊢
    rw [queryList_cons]
    have e : x q = x' q := h q (List.mem_cons_self ..)
    rw [← e, ih (x q) x x' fun r hr => h r (List.mem_cons_of_mem _ hr)]

/-! ### Every query of the ideal program is a chain step or a PRF request -/

def Asked (q : Query) : Prop := (cls q).isSome = true ∨ classifyQuery q = .prf

def AP {β : Type} (p : OracleComp HashSpec β) : Prop := ∀ x, ∀ q ∈ queryList x p, Asked q

theorem ap_pure {β : Type} (b : β) : AP (pure b : OracleComp HashSpec β) :=
  fun _ q h => by simp [queryList_pure] at h

theorem ap_bind {β γ : Type} (p : OracleComp HashSpec β) (f : β → OracleComp HashSpec γ)
    (hp : AP p) (hf : ∀ b, AP (f b)) : AP (p >>= f) := by
  intro x q hq
  rw [queryList_bind] at hq
  rcases List.mem_append.mp hq with h | h
  · exact hp x q h
  · exact hf _ x q h

theorem ap_query {β : Type} (q : Query) (f : BitVec 256 → OracleComp HashSpec β) (hq : Asked q)
    (hf : ∀ a, AP (f a)) : AP (Alias29.Contest.hQuery q >>= f) := by
  intro x r hr
  rw [show (Alias29.Contest.hQuery q >>= f) = (liftM (HashSpec.query q) >>= f) from rfl,
    queryList_cons] at hr
  rcases List.mem_cons.mp hr with e | e
  · rw [e]; exact hq
  · exact hf _ x r e

theorem ap_seqM {α : Type} (f : ℕ → OracleComp HashSpec α) (hf : ∀ i, AP (f i)) :
    ∀ n i, AP (seqM f n i) := by
  intro n
  induction n with
  | zero => intro i; exact ap_pure _
  | succ n ih =>
    intro i
    exact ap_bind _ _ (hf i) fun _ => ap_bind _ _ (ih (i + 1)) fun _ => ap_pure _

theorem ap_coefs (seed : BitVec 128) (l tree g : ℕ) : AP (coefsM seed l tree g) := by
  unfold coefsM
  refine ap_bind _ _ (ap_seqM _ (fun c => ?_) _ _) fun _ => ap_pure _
  intro x r hr
  have e : queryList x (ShrincsGolfCandidate.S2795.Scheme.hQuery (wirePrfHt l tree g c seed)) =
      [wirePrfHt l tree g c seed] := rfl
  rw [e, List.mem_singleton] at hr
  subst hr
  exact Or.inr (Uniform2752.Reader.PlaceTop.classify_prf _ _ _ _ _ _)

section
variable (l t : ℕ) (hl : l < 4) (ht : t < treesL l)
include hl ht

theorem ap_chainL (lf c : ℕ) (ends : List Node) (hlf : lf < htN l) (hc : c < chainsL l) :
    ∀ n st x0, st + n + 1 ≤ widthL l c → AP (chainL l t lf c ends st n x0) := by
  intro n
  induction n with
  | zero => intro st x0 _; exact ap_pure _
  | succ n ih =>
    intro st x0 h
    refine ap_query _ _ ?_ fun a => ap_bind _ _ (ih (st + 1) _ (by omega)) fun _ => ap_pure _
    left
    rw [cls_step l t lf c st ends x0 hl ht hlf hc (by omega)]
    rfl

theorem ap_chainsLs (lf : ℕ) (co : List ℕ) (hlf : lf < htN l) :
    ∀ k c ends, c + k ≤ chainsL l → AP (chainsLs l t lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends _; exact ap_pure _
  | succ k ih =>
    intro c ends h
    have hw := widthL_pos l c
    exact ap_bind _ _ (ap_chainL l t hl ht lf c ends hlf (by omega) _ 0 _ (by omega)) fun _ =>
      ap_bind _ _ (ih (c + 1) _ (by omega)) fun _ => ap_pure _

theorem ap_walkL (sk : SecretKey) : ∀ k i co, i + k ≤ htN l → AP (walkL sk l t k i co) := by
  intro k
  induction k with
  | zero => intro i co _; exact ap_pure _
  | succ k ih =>
    intro i co h
    refine ap_bind _ _ ?_ fun co' => ap_bind _ _ (ap_chainsLs l t hl ht i co' (by omega) _ 0 []
      (by omega)) fun _ => ap_bind _ _ (ih (i + 1) co' (by omega)) fun _ => ap_pure _
    unfold refreshL
    split
    · exact ap_coefs _ _ _ _
    · exact ap_pure _
end

theorem ap_treeSeq (sk : SecretKey) (l : ℕ) (hl : l < 4) :
    ∀ k t, t + k ≤ treesL l → AP (treeSeq sk l k t) := by
  intro k
  induction k with
  | zero => intro t _; exact ap_pure _
  | succ k ih =>
    intro t h
    exact ap_bind _ _ (ap_walkL l t hl (by omega) sk _ 0 [] (by omega)) fun _ => ih (t + 1) (by omega)

theorem ap_all (sk : SecretKey) : AP (allTrees sk) := by
  unfold allTrees
  exact ap_bind _ _ (ap_treeSeq sk 3 (by decide) _ 0 (by omega)) fun _ =>
    ap_bind _ _ (ap_treeSeq sk 2 (by decide) _ 0 (by omega)) fun _ =>
      ap_bind _ _ (ap_treeSeq sk 1 (by decide) _ 0 (by omega)) fun _ =>
        ap_treeSeq sk 0 (by decide) _ 0 (by omega)

/-! ### Composition -/

/-- A stage that fixes every chain step and PRF request leaves the true packets unchanged. -/
theorem compose_tp (sk : SecretKey) (X Y : Query → BitVec 256) (hg : ∀ q, Asked q → Y q = X q)
    (k : ℕ) : (allSched sk).tp k Y = (allSched sk).tp k X := by
  rw [allSched_tp, allSched_tp]
  unfold kth
  rw [queryList_congr (allTrees sk) X Y fun q hq => (hg q (ap_all sk X q hq)).symm]

/-- **Piece 1.** After the chain placement, any stage `g` that fixes every chain step and PRF
request keeps the chain identity. -/
theorem compose_placed (sk : SecretKey) (y : Query → BitVec 256)
    (g : (Query → BitVec 256) → Query → BitVec 256) (hg : ∀ X q, Asked q → g X q = X q)
    (k : ℕ) (hk : k < total) :
    g ((allSched sk).placeUpTo (allSched sk).n y)
        ((allSched sk).tp k (g ((allSched sk).placeUpTo (allSched sk).n y))) =
      y ((allSched sk).d0 k) := by
  rw [compose_tp sk _ _ (hg _) k]
  have hc : (allSched sk).cls ((allSched sk).tp k ((allSched sk).placeUpTo (allSched sk).n y)) =
      some k := (allSched sk).htp k (by rw [allSched_n]; exact hk) _
  rw [allSched_cls] at hc
  rw [hg _ _ (Or.inl (by rw [hc]; rfl))]
  exact all_placed sk y k hk

/-- The chain placement itself fixes every PRF request, so installed PRF answers survive it. -/
theorem placed_prf (sk : SecretKey) (y : Query → BitVec 256) (q : Query)
    (h : classifyQuery q = .prf) : (allSched sk).placeUpTo (allSched sk).n y q = y q :=
  placed_off_chain sk y q fun l t lf c st he => by rw [he] at h; cases h

/-! ### Tag and kind of the asked cells -/

theorem ite_ne {α : Type} {c : Prop} [Decidable c] {a b x : α} (ha : a ≠ x) (hb : b ≠ x) :
    (if c then a else b) ≠ x := by
  split
  · exact ha
  · exact hb

theorem words_chain (w0 w1 : ℕ) {l t lf c st : ℕ} (h : classifyWords w0 w1 = .wotsChain l t lf c st) :
    w0 % 256 = 0 ∧ w0 / 256 % 16 = 0 := by
  unfold classifyWords at h
  dsimp only at h
  by_cases a : w0 % 256 = 0
  · by_cases b : w0 / 256 % 16 = 0
    · exact ⟨a, b⟩
    · rw [if_neg (show ¬(w0 / 256 % 16 = 0 ∧ w0 / 4096 % 16 < 4) from fun e => b e.1)] at h
      refine absurd h ?_
      repeat' apply ite_ne
      all_goals (intro e; cases e)
  · rw [if_neg a] at h
    refine absurd h ?_
    repeat' apply ite_ne
    all_goals (intro e; cases e)

theorem words_prf (w0 w1 : ℕ) (h : classifyWords w0 w1 = .prf) : w0 % 256 = 1 := by
  unfold classifyWords at h
  dsimp only at h
  by_cases a : w0 % 256 = 1
  · exact a
  · rw [if_neg a] at h
    refine absurd h ?_
    repeat' apply ite_ne
    all_goals (intro e; cases e)

/-- The shape of a chain step or PRF request. -/
def Shape (q : Query) : Prop :=
  frame q = none ∧ q.1 = 0 ∧
    (((unpackWord q.2 0).toNat % 256 = 0 ∧ (unpackWord q.2 0).toNat / 256 % 16 = 0) ∨
      (unpackWord q.2 0).toNat % 256 = 1)

theorem kind_shape (q : Query) (k : PacketKind) (hk : classifyQuery q = k)
    (h : (∃ l t lf c st, k = .wotsChain l t lf c st) ∨ k = .prf) : Shape q := by
  unfold classifyQuery at hk
  split_ifs at hk with h1 h2
  · rcases h with ⟨_, _, _, _, _, e⟩ | e <;> rw [e] at hk <;> cases hk
  · rcases h with ⟨_, _, _, _, _, e⟩ | e <;> rw [e] at hk <;> cases hk
  · refine ⟨Option.not_isSome_iff_eq_none.mp h1, not_not.mp h2, ?_⟩
    rcases h with ⟨l, t, lf, c, st, e⟩ | e
    · rw [e] at hk
      exact Or.inl (words_chain _ _ hk)
    · rw [e] at hk
      exact Or.inr (words_prf _ _ hk)

theorem cls_kind (q : Query) (h : (cls q).isSome = true) :
    ∃ l t lf c st, classifyQuery q = .wotsChain l t lf c st := by
  unfold cls at h
  generalize classifyQuery q = k at h ⊢
  cases k <;> simp_all [clsK]

/-- **Disjointness.** Every asked cell is an unframed one-block query whose first word has tag `0`
and kind `0`, or tag `1`. -/
theorem asked_shape (q : Query) (h : Asked q) : Shape q := by
  rcases h with h | h
  · obtain ⟨l, t, lf, c, st, e⟩ := cls_kind q h
    exact kind_shape q _ e (Or.inl ⟨l, t, lf, c, st, rfl⟩)
  · exact kind_shape q _ h (Or.inr rfl)

/-- A stage that changes only cells outside `Shape` fixes every asked cell. -/
theorem fixes_of_shape (g : (Query → BitVec 256) → Query → BitVec 256)
    (hg : ∀ X q, Shape q → g X q = X q) : ∀ X q, Asked q → g X q = X q :=
  fun X q h => hg X q (asked_shape q h)

#print axioms queryList_congr
#print axioms ap_all
#print axioms compose_tp
#print axioms compose_placed
#print axioms placed_prf
#print axioms asked_shape
end Uniform2752.Reader.PlaceCompose
