import Mathlib.Data.Fintype.Sigma
import SignLogCapPrefix2752
import TopReturn2752
import Top2752Recovery
import Uniform2752TopKey
import SignTopTokens
import Uniform2752KeyTreeLayer
import Uniform2752MaskOwnerWitness

/-!
Stage B.3: Generic per-message tail and `AverageEvidence` consumer for the 15-payment
moving-limit failure-log signer (`docs/reduction/Uniform2754WorkerThreeLogTermination2752.md` §6,
`docs/reduction/Uniform2754WorkerThreeLogCap2752.md` §3–§4, and
`docs/reduction/VacuityAudit13_2752.md` §5.3).

This module is generic in `sub : Submission`, `visit`, and `S` (no concrete log-image binary
imports), while fixing the shared HT3 key event `KeygenTie.plan.lost sk`, the root mark
conditioning `markedLost sk μ`, and the failure-log address regions `C s D` and `R D`.

Image obligations are factored into minimal structures:
1. `ActiveCappedRows sub visit S sk m μ D`: one `CappedFirstPass` witness per active stage in
   the un-replayed fresh tail on active states `Active i j` (`j < 15 ∧ i < 2 ^ 25 - j * 2 ^ 21`),
   together with `.ofReadyPhys` and `hasCappedRows_of_all` (via `enlarge`).
2. `CapActualCover sub visit sk m`: failed sign runs under a root pair `p` satisfy
   `gaveUpCap (jobPhys (Signer.TopTokens.mark p) (visit sk m)) m (initialState sub .sign (sk, m)) h = true`
   (together with `.ofStopped`).
3. `CapStageModel sub visit S sk m`: the four `TargetStages` structural facts (`loaded`,
   `compose`, `guarded`, `replay`), together with `.ofLocations`.

Main results:
- `cap_tail_lt`: `Pr[good key ∧ output = none | CostBound.joint (KeygenTie.plan.lost sk) (sub.run .sign (sk, m))] < (58 / 10000) / 2 ^ 395`;
- `cap_tail_le`: `... ≤ 1 / 2 ^ 395` (matching `SignLogComplete2752`);
- `cap_failure_evidence` and `cap_average_evidence`: `FailureEvidence` and `AverageEvidence sub`
  at `lost = KeygenTie.plan.lost` and `eK = 717 / 2 ^ 142`.
-/

namespace Uniform2752.GiveUp.Phys.LogCapTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.Shortage (Ans)
open Alias29.Images.FieldTree (Node)
open Alias29.U2752 Alias29.U2752.MaskClasses
open Alias29.U2752.PacketClassifier (classifyQuery)
open Alias29.U2752.SignLogCapPotential Alias29.U2752.SignLogCapStop
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (History Loaded)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.SignRows (idx Shares Stages Within)
open Uniform2752.KeyTreeSep (KeyWord QAll keyWord_wireCircuit qall_bind qall_query qall_pure
  qall_map qall_root_layer footprint_of_qall not_keyWord_message)
open Uniform2752.CapRowBounds (CappedFirstPass)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Uniform2752.Top (Site Draw EmptyRoot)
open scoped Classical BigOperators ENNReal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

/-! ### 1. Failure-log address regions `C s D`, `R D` and finite table enlargement `Covers` -/

/-- Stage-address projection (`0` leaf, `1` branch, `2` suffix, `3` top). -/
def addr : ℕ → Digest.Place → Addr
  | 0, p => .leaf p
  | 1, p => .branch p.2
  | 2, p => .suffix p.2.2
  | _, p => .top p.2.2.2

/-- Non-key coordinates belonging to stage `k` at place `p`. -/
def R (D : Finset Query) (k : ℕ) (p : Digest.Place) : Set D :=
  {d | k ≤ 3 ∧ row2752 d.val = some (addr k p) ∧ ¬ KeyWord d.val}

/-- Common coordinates (all key-tree queries plus unindexed non-message queries). -/
def C (s : MachineState) (D : Finset Query) : Set D :=
  {d | KeyWord d.val ∨ (row2752 d.val = none ∧ d.val ∉ Set.range (message s))}

theorem addr_rank (k : ℕ) (p : Digest.Place) (hk : k ≤ 3) : (addr k p).rank = k := by
  interval_cases k <;> rfl

theorem addr_eq (k : ℕ) (p q : Digest.Place) : addr k p = addr k q ↔ Shares k p q := by
  rcases k with _ | _ | _ | k <;> simp only [addr, Shares, Addr.leaf.injEq,
    Addr.branch.injEq, Addr.suffix.injEq, Addr.top.injEq]

theorem regionsApart (D : Finset Query) : RegionsApart (R D) := by
  rintro k j p q d ⟨hk, hp, _⟩ ⟨hj, hq, _⟩
  have e := Option.some.inj (hp.symm.trans hq)
  have eq : k = j := (addr_rank k p hk).symm.trans
    ((congrArg Addr.rank e).trans (addr_rank j q hj))
  subst j
  exact ⟨rfl, (addr_eq k p q).mp e⟩

theorem regionsAddr (D : Finset Query) : RegionsAddr (R D) := by
  intro k p q h
  unfold R
  rw [(addr_eq k p q).mpr h]

private theorem tag_class (q : Query)
    (tag : (unpackWord q.2 0).toNat = 2 ∨ (unpackWord q.2 0).toNat = 3) :
    classifyQuery q = .framed ∨ classifyQuery q = .other := by
  unfold classifyQuery
  split
  · exact .inl rfl
  right
  split
  · rfl
  rcases tag with e | e <;> rw [e] <;> rfl

private theorem tag_row (q : Query)
    (tag : (unpackWord q.2 0).toNat = 2 ∨ (unpackWord q.2 0).toNat = 3) :
    row2752 q = none := by
  have c := tag_class q tag
  have e : offerAddr2752 q = none := by
    cases h : OfferClass.offerOf q with
    | none => simp only [offerAddr2752, h, Option.bind_none]
    | some o =>
      obtain ⟨_, hk⟩ := offerOf_class h
      rcases c with hc | hc <;> rw [hc] at hk <;> cases hk
  unfold row2752 kindRow
  rcases c with hc | hc <;> rw [hc, e] <;> rfl

theorem message_tag (s : MachineState) (sa : Salt) :
    (unpackWord (message s sa).2 0).toNat = 3 := by
  simp only [message, block, query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
  rfl

theorem seed_row (s : MachineState) : row2752 (seed s) = none := by
  apply tag_row
  left
  simp only [seed, block, query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
  rfl

theorem noMsgR {D : Finset Query} (s : MachineState) (k : ℕ) (p : Digest.Place)
    (d : D) (hd : d ∈ R D k p) : d.val ∉ Set.range (message s) := by
  rintro ⟨sa, e⟩
  have h := hd.2.1
  rw [← e, tag_row _ (.inr (message_tag s sa))] at h
  cases h

theorem noSeedR {D : Finset Query} (s : MachineState) (k : ℕ) (p : Digest.Place)
    (d : D) (hd : d ∈ R D k p) : d.val ≠ seed s := by
  intro e
  have h := hd.2.1
  rw [e, seed_row] at h
  cases h

theorem common_disjoint {D : Finset Query} (s : MachineState) (k : ℕ) (p : Digest.Place) :
    Disjoint (R D k p) (C s D) := by
  apply Set.disjoint_left.mpr
  rintro d ⟨_, eq, off⟩ (key | ⟨un, _⟩)
  · exact off key
  · rw [un] at eq
    cases eq

theorem noMsgC {D : Finset Query} (s : MachineState) (d : D) (hd : d ∈ C s D) :
    d.val ∉ Set.range (message s) := by
  rcases hd with key | h
  · rintro ⟨sa, e⟩
    rw [← e] at key
    exact not_keyWord_message s sa key
  · exact h.2

attribute [local irreducible] footprint seed message index stream

private def tableBound (M : ℕ) : Finset Query :=
  Finset.univ.image (fun x : (n : Fin M) × Fin (2 ^ (8 * (64 * (n.val + 1)))) =>
    (⟨x.1.val, BitVec.ofFin x.2⟩ : Query))

private theorem mem_tableBound {M : ℕ} (q : Query) (ok : q.1 < M) : q ∈ tableBound M := by
  unfold tableBound
  rw [Finset.mem_image]
  exact ⟨⟨⟨q.1, ok⟩, q.2.toFin⟩, Finset.mem_univ _, rfl⟩

attribute [local irreducible] tableBound

/-- `D` contains every RISC-V machine hash input `hashInput s`. -/
def Covers (D : Finset Query) : Prop :=
  ∀ s : MachineState, hashInput s ∈ D

/-- Every finite query set `D` can be enlarged to a finite superset `E` satisfying `Covers E`. -/
private theorem enlargeN (D : Finset Query) (N : ℕ) (hN : 2 ^ 64 ≤ N) :
    ∃ E : Finset Query, D ⊆ E ∧ Covers E := by
  refine ⟨D ∪ tableBound N, Finset.subset_union_left, ?_⟩
  intro s
  apply Finset.mem_union_right
  apply mem_tableBound
  change (s.getReg .x11).toNat / 64 - 1 < N
  have h := (s.getReg .x11).isLt
  omega

theorem enlarge (D : Finset Query) : ∃ E : Finset Query, D ⊆ E ∧ Covers E :=
  enlargeN D (2 ^ 64) le_rfl

/-! ### 2. Guarded stage span, `TableReach`, `VisitReads`, and `Locations` -/

/-- Query guard for stage address `u`: non-message tag (`≠ 3`) and any `row2752` index equals `u`. -/
def permitted (u : Addr) (q : Query) : Prop :=
  unpackWord q.2 0 ≠ 3 ∧ ∀ b, row2752 q = some b → b = u

def guardAt (j : ℕ) (p : Digest.Place) : Query → Prop :=
  permitted (addr j p)

/-- Static stage query guards for all four stages of `S`. -/
structure Guarded {O Out : Type} (P : ℕ → Digest.Place → Query → Prop)
    (S : Salt → BitVec 256 → Stages O Out) : Prop where
  g3 : ∀ r a p, QAll (P 3 p) ((S r a).s3 p)
  g2 : ∀ r a p o, QAll (P 2 p) ((S r a).s2 p o)
  g1 : ∀ r a p o, QAll (P 1 p) ((S r a).s1 p o)
  g0 : ∀ r a p o, QAll (P 0 p) ((S r a).s0 p o)

private def levelOf {Out : Type} : Stage ⊕ Out → ℕ
  | .inl st => idx st
  | .inr _ => 0

private def Span {Out : Type} (P : ℕ → Query → Prop) (k : ℕ)
    (u : OracleComp HashSpec (Stage ⊕ Out)) : Prop :=
  ∀ h : Hash, levelOf (evalWithAnswerFn h u) ≤ k ∧
    ∀ q ∈ Asked.calls h u, ∃ j, levelOf (evalWithAnswerFn h u) ≤ j ∧ j ≤ 3 ∧ P j q

private theorem span_pure {Out : Type} {P : ℕ → Query → Prop} {k : ℕ}
    (a : Stage ⊕ Out) (ok : levelOf a ≤ k) : Span P k (pure a) :=
  fun _ => ⟨ok, fun _ hq => False.elim (List.not_mem_nil hq)⟩

private theorem span_bind {α Out : Type} {P : ℕ → Query → Prop} {k : ℕ}
    (p : OracleComp HashSpec α) (f : α → OracleComp HashSpec (Stage ⊕ Out))
    {j : ℕ} (lo : j ≤ k) (hi : j ≤ 3)
    (legal : ∀ h q, q ∈ Asked.calls h p → P j q)
    (next : ∀ a, Span P j (f a)) : Span P k (p >>= f) := by
  intro h
  obtain ⟨low, tail⟩ := next (evalWithAnswerFn h p) h
  rw [evalWithAnswerFn_bind, Asked.calls_bind]
  refine ⟨low.trans lo, fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hp | hf
  · exact ⟨j, low, hi, legal h q hp⟩
  · exact tail q hf

private theorem calls_allowed {α : Type} {p : OracleComp HashSpec α} {A : Query → Prop}
    (g : QAll A p) (h : Hash) (q : Query) (hq : q ∈ Asked.calls h p) : A q :=
  footprint_of_qall A p g q (Asked.calls_subset_footprint h p q hq)

section QAllWeaken
attribute [local semireducible] QAll

private theorem qall_weaken {α : Type} {p : OracleComp HashSpec α} {A B : Query → Prop}
    (e : ∀ q, A q → B q) (ok : QAll A p) : QAll B p := by
  induction p using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q f ih =>
    change A q ∧ ∀ v, QAll A (f v) at ok
    exact ⟨e q ok.1, fun v => ih v (ok.2 v)⟩

end QAllWeaken

private theorem Guarded.span {O Out : Type} {G : ℕ → Digest.Place → Query → Prop}
    {S : Salt → BitVec 256 → Stages O Out}
    (g : Guarded G S) (r : Salt) (a : BitVec 256) (p : Digest.Place) :
    Span (fun j => G j p) 3 ((S r a).compose p) := by
  unfold Stages.compose
  refine span_bind _ _ (j := 3) le_rfl le_rfl (calls_allowed (g.g3 r a p)) ?_
  intro u
  split
  · refine span_bind _ _ (j := 2) (by decide) (by decide) (calls_allowed (g.g2 r a p _)) ?_
    intro v
    split
    · refine span_bind _ _ (j := 1) (by decide) (by decide) (calls_allowed (g.g1 r a p _)) ?_
      intro w
      split
      · refine span_bind _ _ (j := 0) (by decide) (by decide) (calls_allowed (g.g0 r a p _)) ?_
        intro t
        apply span_pure
        cases t.2 <;> exact le_rfl
      · exact span_pure _ le_rfl
    · exact span_pure _ le_rfl
  · exact span_pure _ le_rfl

private theorem Guarded.all {O Out : Type} {G : ℕ → Digest.Place → Query → Prop}
    {S : Salt → BitVec 256 → Stages O Out}
    (g : Guarded G S) (r : Salt) (a : BitVec 256) (p : Digest.Place)
    {A : Query → Prop} (adm : ∀ j, j ≤ 3 → ∀ q, G j p q → A q) :
    QAll A ((S r a).compose p) := by
  unfold Stages.compose
  refine qall_bind _ _ _ (qall_weaken (adm 3 le_rfl) (g.g3 r a p)) ?_
  intro u
  split
  · refine qall_bind _ _ _ (qall_weaken (adm 2 (by decide)) (g.g2 r a p _)) ?_
    intro v
    split
    · refine qall_bind _ _ _ (qall_weaken (adm 1 (by decide)) (g.g1 r a p _)) ?_
      intro w
      split
      · exact qall_bind _ _ _ (qall_weaken (adm 0 (by decide)) (g.g0 r a p _))
          (fun _ => qall_pure _ _)
      · exact qall_pure _ _
    · exact qall_pure _ _
  · exact qall_pure _ _

theorem zones (s : MachineState) (D : Finset Query) :
    ∀ j, j ≤ 3 → ∀ p q, guardAt j p q → q ∉ Set.range (message s) ∧
      ∀ hq : q ∈ D, (⟨q, hq⟩ : D) ∈ C s D ∪ R D j p := by
  intro j hj p q ok
  have nm : q ∉ Set.range (message s) := by
    rintro ⟨r, e⟩
    change message s r = q at e
    subst q
    exact ok.1 (BitVec.eq_of_toNat_eq (message_tag s r))
  refine ⟨nm, fun hq => ?_⟩
  by_cases key : KeyWord q
  · exact Or.inl (Or.inl key)
  cases e : row2752 q with
  | none => exact Or.inl (Or.inr ⟨e, nm⟩)
  | some b => exact Or.inr ⟨hj, e.trans (congrArg some (ok.2 b e)), key⟩

/-- Construct `TableReach` on `(C s D, footPhys (C s D) (R D))` from `Guarded` and `compose`. -/
def tableReachOfGuarded {O Out : Type} {s : MachineState} {D : Finset Query}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    {S : Salt → BitVec 256 → Stages O Out}
    (g : Guarded guardAt S) (compose : ∀ r a p, visit r a p = (S r a).compose p) :
    TableReach (D := D) s visit :=
  let z := zones s D
  (RunReach.mk (C s D) (footPhys (C s D) (R D)) (fullPhys (C s D) (R D))
    (by
      intro h r a p st q ev called _ hq
      rw [compose] at ev called
      obtain ⟨j, hj, hi, gq⟩ := (g.span r a p h).2 q called
      rw [ev] at hj
      rcases (z j hi p q gq).2 hq with hc | hr
      · exact Or.inl hc
      · exact Or.inr ⟨j, hj, hi, hr⟩)
    (by
      intro h r a p q called _ hq
      rw [compose] at called
      obtain ⟨j, _, hi, gq⟩ := (g.span r a p h).2 q called
      rcases (z j hi p q gq).2 hq with hc | hr
      · exact Or.inl hc
      · exact Or.inr ⟨j, hi, hr⟩)).toTable

/-- Deduce `Loop.VisitReads (jobPhys mark visit)` from `Guarded` and `compose` (no message queries). -/
theorem visitReadsOfGuarded {O Out : Type} {s : MachineState}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    {S : Salt → BitVec 256 → Stages O Out}
    (g : Guarded guardAt S) (compose : ∀ r a p, visit r a p = (S r a).compose p)
    (mark : Digest.Mark) (h : Hash) :
    Uniform2752.Loop.VisitReads (jobPhys mark visit) s (2 ^ 25) h := by
  have z := zones s ∅
  have safe : ∀ r a p, ∀ q ∈ footprint (liftM (visit r a p) : OracleComp World _),
      q ∉ Set.range (message s) := by
    intro r a p
    rw [compose]
    exact footprint_of_qall _ _ (g.all r a p (A := fun q => q ∉ Set.range (message s))
      (fun j hj q hq => (z j hj p q hq).1))
  intro n _ a p q hq hm
  exact False.elim (safe (Uniform2752.Loop.nonce (start (h (seed s))) (2 ^ 25) n) a p q hq hm)

/-- Replay flags and call locations (`SignLogLocations2752` shape) for `ReplayFacts` construction. -/
structure StageFlags {O Out : Type}
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (S : Salt → BitVec 256 → Stages O Out) : Prop where
  compose : ∀ sa a p, visit sa a p = (S sa a).compose p
  ok3 : ∀ sa a sa' a' p q, Shares 3 p q → ∀ t : Hash,
    (evalWithAnswerFn t ((S sa a).s3 p)).2.1 = (evalWithAnswerFn t ((S sa' a').s3 q)).2.1
  ok2 : ∀ sa a sa' a' p q, Shares 2 p q → ∀ (t : Hash) o,
    (evalWithAnswerFn t ((S sa a).s2 p o)).2.1 = (evalWithAnswerFn t ((S sa' a').s2 q o)).2.1
  ok1 : ∀ sa a sa' a' p q, Shares 1 p q → ∀ (t : Hash) o,
    (evalWithAnswerFn t ((S sa a).s1 p o)).2.1 = (evalWithAnswerFn t ((S sa' a').s1 q o)).2.1
  carry3 : ∀ sa a sa' a' p q, Shares 2 p q → ∀ t : Hash,
    (evalWithAnswerFn t ((S sa a).s3 p)).2.2 = (evalWithAnswerFn t ((S sa' a').s3 q)).2.2
  carry2 : ∀ sa a sa' a' p q, Shares 1 p q → ∀ (t : Hash) o,
    (evalWithAnswerFn t ((S sa a).s2 p o)).2.2 = (evalWithAnswerFn t ((S sa' a').s2 q o)).2.2

structure StageLocations {O Out : Type} (s : MachineState) (D : Finset Query)
    (S : Salt → BitVec 256 → Stages O Out) : Prop where
  third : ∀ (x : RetryPrefix.Env D (2 ^ 25)) sa a p,
    ∀ q ∈ Asked.calls (RetryPrefix.table s x) ((S sa a).s3 p),
      q ∈ liftD (C s D ∪ R D 3 p)
  second : ∀ (x : RetryPrefix.Env D (2 ^ 25)) sa a p o,
    ∀ q ∈ Asked.calls (RetryPrefix.table s x) ((S sa a).s2 p o),
      q ∈ liftD (C s D ∪ R D 3 p ∪ R D 2 p)
  first : ∀ (x : RetryPrefix.Env D (2 ^ 25)) sa a p o,
    ∀ q ∈ Asked.calls (RetryPrefix.table s x) ((S sa a).s1 p o),
      q ∈ liftD (C s D ∪ R D 3 p ∪ R D 2 p ∪ R D 1 p)

private theorem within_of_calls {X : Type} {L : Set Query} {h : Hash}
    {p : OracleComp HashSpec X} (e : ∀ q ∈ Asked.calls h p, q ∈ L) : Within L h p := by
  induction p using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
    change ∀ v ∈ q :: Asked.calls h (k (h q)), v ∈ L at e
    change q ∈ L ∧ Within L h (k (h q))
    exact ⟨e q (List.mem_cons_self ..), ih (h q) fun v hv => e v (List.mem_cons_of_mem _ hv)⟩

theorem StageLocations.toReplay {O Out : Type} {s : MachineState} {D : Finset Query}
    {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
    {S : Salt → BitVec 256 → Stages O Out}
    (loc : StageLocations s D S) (f : StageFlags visit S) :
    ReplayFacts s visit S (C s D) (R D) :=
  ⟨f.compose, f.ok3, f.ok2, f.ok1, f.carry3, f.carry2,
    fun x sa a p => within_of_calls (loc.third x sa a p),
    fun x sa a p o => within_of_calls (loc.second x sa a p o),
    fun x sa a p o => within_of_calls (loc.first x sa a p o),
    noMsgC s, noMsgR s⟩

/-! ### 3. Shared HT3 key event (`capPlan` = `KeygenTie.plan`) and root-mark conditioning `markedLost` -/

section WordScan
open Alias29.U2752.Top

private theorem word_tip (T : List (Node × Node × Node)) (j n : Nat) :
    QAll KeyWord (tipP T j n) :=
  qall_query _ _ _ (keyWord_wireCircuit _ _ _ _ _ _) fun _ => qall_pure _ _

private theorem word_ask (j : Nat) (l r : Top.St) (p : Nat × Nat) :
    QAll KeyWord (askP j l r p) :=
  qall_query _ _ _ (keyWord_wireCircuit _ _ _ _ _ _) fun _ => qall_pure _ _

private theorem word_fill (j : Nat) {nl nr : Top.St → OracleComp HashSpec (Bool × Top.St)}
    (left : ∀ s, QAll KeyWord (nl s)) (right : ∀ s, QAll KeyWord (nr s)) :
    ∀ n x, QAll KeyWord (fillP j nl nr n x) := by
  intro n
  induction n with
  | zero => intro _; exact qall_pure _ _
  | succ n ih =>
    intro x
    unfold fillP
    split
    · exact qall_pure _ _
    split
    · refine qall_bind _ _ _ (left _) ?_
      intro a
      split
      · exact ih _
      · exact qall_pure _ _
    · refine qall_bind _ _ _ (right _) ?_
      intro a
      split
      · exact ih _
      · exact qall_pure _ _

private theorem word_next (T : List (Node × Node × Node)) (u : Top.Shape) :
    ∀ s, QAll KeyWord (nextP T u s) := by
  induction u with
  | tip j =>
    intro s
    cases s with
    | join => exact qall_pure _ _
    | tip es =>
      unfold nextP
      split
      · exact qall_bind _ _ _ (word_tip T _ _) fun _ => qall_pure _ _
      · exact qall_pure _ _
  | join j l r il ir =>
    intro s
    cases s with
    | tip => exact qall_pure _ _
    | join es a b n ps =>
      unfold nextP
      split
      · refine qall_bind _ _ _ (word_fill j il ir _ _) ?_
        intro x
        split
        · exact qall_bind _ _ _ (word_ask _ _ _ _) fun _ => qall_pure _ _
        all_goals exact qall_pure _ _
      · exact qall_pure _ _

private theorem word_first (T : List (Node × Node × Node)) : QAll KeyWord (firstPass T) :=
  qall_bind _ _ _ (word_fill 1 (word_next T _) (word_next T _) _ _) fun _ => qall_pure _ _

private theorem word_askB (j : Nat) (le re : List Top.Ent) (p : Nat × Nat) :
    QAll KeyWord (askB j le re p) :=
  qall_query _ _ _ (keyWord_wireCircuit _ _ _ _ _ _) fun _ => qall_pure _ _

private theorem word_tips (T : List (Node × Node × Node)) (j : Nat) :
    ∀ m es, QAll KeyWord (tipsB T j m es) := by
  intro m
  induction m with
  | zero => intro _; exact qall_pure _ _
  | succ m ih =>
    intro es
    unfold tipsB
    exact qall_bind _ _ _ (word_tip T j _) fun _ => ih _

private theorem word_more (j n : Nat) (le re X Y : List Top.Ent) :
    ∀ f es s q, QAll KeyWord (moreB j n le re X Y f es s q) := by
  intro f
  induction f with
  | zero => intro _ _ _; exact qall_pure _ _
  | succ f ih =>
    intro es s q
    unfold moreB
    split
    · exact qall_pure _ _
    cases q with
    | cons => exact qall_bind _ _ _ (word_askB _ _ _ _) fun _ => ih _ _ _
    | nil =>
      dsimp only
      split
      · exact ih _ _ _
      · exact qall_pure _ _

private theorem word_use (j : Nat) (le re F : List Top.Ent) :
    ∀ ps es out, QAll KeyWord (useB j le re F ps es out) := by
  intro ps
  induction ps with
  | nil => intro _ _; exact qall_pure _ _
  | cons p ps ih =>
    intro es out
    unfold useB
    split
    · exact ih _ _
    · exact qall_bind _ _ _ (word_askB _ _ _ _) fun _ => ih _ _

private theorem word_node (T : List (Node × Node × Node)) (j : Nat) (H : Top.Heap) :
    QAll KeyWord (batchNode T j H) := by
  unfold batchNode
  split
  · exact qall_bind _ _ _ (word_tips T _ _ _) fun _ => qall_pure _ _
  · exact qall_bind _ _ _ (word_more _ _ _ _ _ _ _ _ _ _) fun _ =>
      qall_bind _ _ _ (word_use _ _ _ _ _ _ _) fun _ => qall_pure _ _

private theorem word_down (T : List (Node × Node × Node)) :
    ∀ n H, QAll KeyWord (batchDown T n H) := by
  intro n
  induction n with
  | zero => intro _; exact qall_pure _ _
  | succ n ih =>
    intro H
    unfold batchDown
    exact qall_bind _ _ _ (word_node T _ _) ih

private theorem word_recover (T : List (Node × Node × Node)) (x : Top.Half) :
    QAll KeyWord (recover T x) :=
  qall_bind _ _ _ (word_down T _ _) fun _ => qall_pure _ _

/-- Both passes of `Top.scanFull` query only layer-3 `KeyWord`s. -/
theorem word_scan (T : List (Node × Node × Node)) : QAll KeyWord (scanFull.run T) := by
  change QAll KeyWord (fullPass T)
  unfold fullPass
  refine qall_bind _ _ _ (word_first T) ?_
  intro o
  cases o with
  | picked => exact qall_pure _ _
  | retry x => exact word_recover T x

end WordScan

/-- Narrowed 128-bit pair projection (definitionally `KeygenTie.narrow`). -/
def narrowPair (p : Node × Node) : Keygen.RootPackets.Pair :=
  (p.1.setWidth 128, p.2.setWidth 128)

/-- The HT3 two-pass keygen plan (definitionally identical to `KeygenTie.plan`). -/
def capPlan : Keygen.Plan Keygen.RootPackets.Pair :=
  ⟨fun sk => Option.map narrowPair <$> Top.root Top.scanFull sk, (0, 0), Alias29.Images.Pk.root⟩

theorem capPlan_model (sk : SecretKey) :
    capPlan.tree sk = Option.map narrowPair <$> Top.root Top.scanFull sk := rfl

theorem lost_words_of_model {A : Type} (plan : Keygen.Plan A) (f : Node × Node → A)
    (hmodel : ∀ sk, plan.tree sk = Option.map f <$> Top.root Top.scanFull sk)
    (sk : SecretKey) : QAll KeyWord (plan.lost sk) := by
  rw [Keygen.Plan.lost, hmodel sk]
  exact qall_map _ _ _ (qall_map _ _ _ (qall_root_layer Top.scanFull sk word_scan))

theorem lost_words (sk : SecretKey) : QAll KeyWord (capPlan.lost sk) :=
  lost_words_of_model capPlan narrowPair capPlan_model sk

def markOf (o : Option (Node × Node)) : Digest.Mark :=
  Signer.TopTokens.mark (o.getD (0, 0))

/-- Key event restricted to root mark `μ` (`capLostMu` on `capPlan.lost sk` and `Top.root Top.scanFull sk`). -/
def markedLost (sk : SecretKey) (μ : Digest.Mark) : OracleComp HashSpec Bool :=
  capLostMu (capPlan.lost sk) (Top.root Top.scanFull sk) markOf μ

theorem marked_words (sk : SecretKey) (μ : Digest.Mark) : QAll KeyWord (markedLost sk μ) :=
  qall_bind _ _ _ (lost_words sk) fun _ =>
    qall_bind _ _ _ (qall_root_layer Top.scanFull sk word_scan) fun _ => qall_pure _ _

theorem marked_pair (sk : SecretKey) (μ : Digest.Mark) (h : Hash)
    (ok : evalWithAnswerFn h (markedLost sk μ) = false) :
    ∃ p, evalWithAnswerFn h (Top.root Top.scanFull sk) = some p ∧ Signer.TopTokens.mark p = μ := by
  rw [markedLost, eval_capLostMu, Keygen.Plan.lost, capPlan_model,
    evalWithAnswerFn_map, evalWithAnswerFn_map] at ok
  cases e : evalWithAnswerFn h (Top.root Top.scanFull sk) with
  | none => simp [e] at ok
  | some p =>
    refine ⟨p, rfl, ?_⟩
    simpa [e, markOf] using ok

theorem key_direct_le : (717 : ENNReal) / 2 ^ 142 ≤ 2047 / 2 ^ 139 := by
  have real : (717 : ℝ) / 2 ^ 142 ≤ 2047 / 2 ^ 139 := by norm_num
  have h := ENNReal.ofReal_le_ofReal real
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity)] at h
  simpa [ENNReal.ofReal_pow] using h

/-! ### 4. Minimal image input structures (`ActiveCappedRows`, `CapActualCover`, `CapStageModel`) -/

section ImageInputs

variable {O Out : Type}

/-- Minimal row-producer structure (for workers 8 & 9): one `CappedFirstPass` per active stage
in the un-replayed fresh tail on active states `Active i j` (`j < 15 ∧ i < bound j`). -/
structure ActiveCappedRows
    (sub : Submission)
    (visit : SecretKey → Message → Salt → BitVec 256 → Digest.Place →
      OracleComp HashSpec (Stage ⊕ Out))
    (S : SecretKey → Message → Salt → BitVec 256 → Stages O Out)
    (sk : SecretKey) (m : Message) (μ : Digest.Mark) (D : Finset Query) where
  first :
    let s := initialState sub .sign (sk, m)
    ∀ (i j : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2 ^ 25)),
      Active i j →
      ReadyCap s μ (visit sk m)
        (fun z => evalWithAnswerFn (extend D ∅ z.1) (markedLost sk μ) = false) i j fs x →
      ∀ a p, selectPhys μ fs a = some p →
      ∀ k : Fin 4, eligible fs p k → ∀ w : D → Ans,
        CappedFirstPass k.val (R D k.val p) (fun y =>
          failedAt s (S sk m) (remFuel i) x a p k ((placeSub (R D k.val p)).install
            (Refresh.paint (lockedRun s (C s D) (footPhys (C s D) (R D)) fs) x.1 w) y))

/-- Adapter constructing `ActiveCappedRows` from a `CappedFirstPass` stated at `ReadyPhys (n + 1) (k + 1)`. -/
def ActiveCappedRows.ofReadyPhys
    {sub : Submission}
    {visit : SecretKey → Message → Salt → BitVec 256 → Digest.Place →
      OracleComp HashSpec (Stage ⊕ Out)}
    {S : SecretKey → Message → Salt → BitVec 256 → Stages O Out}
    {sk : SecretKey} {m : Message} {μ : Digest.Mark} {D : Finset Query}
    (fp :
      let s := initialState sub .sign (sk, m)
      ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2 ^ 25)),
        ReadyPhys s μ (visit sk m)
          (fun z => evalWithAnswerFn (extend D ∅ z.1) (markedLost sk μ) = false)
          (n + 1) (k + 1) fs x →
        ∀ a p, selectPhys μ fs a = some p →
        ∀ stIdx : Fin 4, eligible fs p stIdx → ∀ w : D → Ans,
          CappedFirstPass stIdx.val (R D stIdx.val p) (fun y =>
            failedAt s (S sk m) n x a p stIdx ((placeSub (R D stIdx.val p)).install
              (Refresh.paint (lockedRun s (C s D) (footPhys (C s D) (R D)) fs) x.1 w) y))) :
    ActiveCappedRows sub visit S sk m μ D where
  first i j fs x hact hr := fp (remFuel i) (25 - j) fs x (readyCap_to_readyPhys hact hr)

/-- Table-enlargement predicate wrapping `ActiveCappedRows`. -/
def HasCappedRows
    (sub : Submission)
    (visit : SecretKey → Message → Salt → BitVec 256 → Digest.Place →
      OracleComp HashSpec (Stage ⊕ Out))
    (S : SecretKey → Message → Salt → BitVec 256 → Stages O Out)
    (sk : SecretKey) (m : Message) (μ : Digest.Mark) : Prop :=
  ∀ D : Finset Query, ∃ E : Finset Query,
    D ⊆ E ∧ Covers E ∧ Nonempty (ActiveCappedRows sub visit S sk m μ E)

/-- Discharge `HasCappedRows` from `∀ D, Covers D → ActiveCappedRows ... D` via `enlarge`. -/
theorem hasCappedRows_of_all
    {sub : Submission}
    {visit : SecretKey → Message → Salt → BitVec 256 → Digest.Place →
      OracleComp HashSpec (Stage ⊕ Out)}
    {S : SecretKey → Message → Salt → BitVec 256 → Stages O Out}
    {sk : SecretKey} {m : Message} {μ : Digest.Mark}
    (fp : ∀ D : Finset Query, Covers D → ActiveCappedRows sub visit S sk m μ D) :
    HasCappedRows sub visit S sk m μ := by
  intro D
  obtain ⟨E, subE, ok⟩ := enlarge D
  exact ⟨E, subE, ok, ⟨fp E ok⟩⟩

/-- Minimal machine-cover structure (for referee / `opus-c1`): under a root pair `p`, a failed
sign run implies `gaveUpCap` on `(jobPhys (Signer.TopTokens.mark p) (visit sk m))`. -/
structure CapActualCover
    (sub : Submission)
    (visit : SecretKey → Message → Salt → BitVec 256 → Digest.Place →
      OracleComp HashSpec (Stage ⊕ Out))
    (sk : SecretKey) (m : Message) : Prop where
  cover : ∀ (h : Hash) (p : Node × Node),
    evalWithAnswerFn h (Top.root Top.scanFull sk) = some p →
    (evalWithAnswerFn h (sub.run .sign (sk, m))).output = none →
    gaveUpCap (jobPhys (Signer.TopTokens.mark p) (visit sk m)) m
      (initialState sub .sign (sk, m)) h = true

/-- Equivalent constructor for `CapActualCover` phrased directly in terms of `stopped (capDriver ...) 0 0 [] h = 1`. -/
theorem CapActualCover.ofStopped
    {sub : Submission}
    {visit : SecretKey → Message → Salt → BitVec 256 → Digest.Place →
      OracleComp HashSpec (Stage ⊕ Out)}
    {sk : SecretKey} {m : Message}
    (hstop : ∀ (h : Hash) (p : Node × Node),
      evalWithAnswerFn h (Top.root Top.scanFull sk) = some p →
      (evalWithAnswerFn h (sub.run .sign (sk, m))).output = none →
      stopped (capDriver (jobPhys (Signer.TopTokens.mark p) (visit sk m)) m
        (initialState sub .sign (sk, m))) 0 0 [] h = 1) :
    CapActualCover sub visit sk m :=
  ⟨fun h p hp hnone =>
    (gaveUpCap_iff_stopped (jobPhys (Signer.TopTokens.mark p) (visit sk m)) m
      (initialState sub .sign (sk, m)) h).mpr (hstop h p hp hnone)⟩

/-- Target-stage structural facts (`loaded`, `compose`, `guarded`, `replay`) already present
on `TargetStages`. -/
structure CapStageModel
    (sub : Submission)
    (visit : SecretKey → Message → Salt → BitVec 256 → Digest.Place →
      OracleComp HashSpec (Stage ⊕ Out))
    (S : SecretKey → Message → Salt → BitVec 256 → Stages O Out)
    (sk : SecretKey) (m : Message) : Prop where
  loaded : Loaded (initialState sub .sign (sk, m)) m
  compose : ∀ sa a p, visit sk m sa a p = (S sk m sa a).compose p
  guarded : Guarded guardAt (S sk m)
  replay : ∀ (D : Finset Query), Covers D →
    ReplayFacts (initialState sub .sign (sk, m)) (visit sk m) (S sk m)
      (C (initialState sub .sign (sk, m)) D) (R D)

/-- Build `CapStageModel` from `Loaded`, `Guarded`, `StageFlags`, and `StageLocations`. -/
theorem CapStageModel.ofLocations
    {sub : Submission}
    {visit : SecretKey → Message → Salt → BitVec 256 → Digest.Place →
      OracleComp HashSpec (Stage ⊕ Out)}
    {S : SecretKey → Message → Salt → BitVec 256 → Stages O Out}
    {sk : SecretKey} {m : Message}
    (loaded : Loaded (initialState sub .sign (sk, m)) m)
    (guarded : Guarded guardAt (S sk m))
    (flags : StageFlags (visit sk m) (S sk m))
    (loc : ∀ D : Finset Query, Covers D →
      StageLocations (initialState sub .sign (sk, m)) D (S sk m)) :
    CapStageModel sub visit S sk m :=
  ⟨loaded, flags.compose, guarded, fun D hD => (loc D hD).toReplay flags⟩

end ImageInputs

/-! ### 5. Per-mark weighted tail, mark-summed `< 0.0058 / 2 ^ 395` tail, and `AverageEvidence` -/

section TailAssembly

variable {O Out : Type} {sub : Submission}
  {visit : SecretKey → Message → Salt → BitVec 256 → Digest.Place →
    OracleComp HashSpec (Stage ⊕ Out)}
  {S : SecretKey → Message → Salt → BitVec 256 → Stages O Out}

theorem cap_active_rate {sk : SecretKey} {m : Message} {μ : Digest.Mark} {D : Finset Query}
    (st : CapStageModel sub visit S sk m) (hD : Covers D)
    (fp : ActiveCappedRows sub visit S sk m μ D) :
    CapFrameRate (initialState sub .sign (sk, m)) μ (visit sk m) (markedLost sk μ)
      (C (initialState sub .sign (sk, m)) D)
      (footPhys (C (initialState sub .sign (sk, m)) D) (R D)) :=
  (CapRowInput.mk (st.replay D hD) (regionsApart D)
    (common_disjoint (initialState sub .sign (sk, m)))
    (noSeedR (initialState sub .sign (sk, m))) fp.first).bound

theorem cap_conditioned {sk : SecretKey} {m : Message}
    (work : CapActualCover sub visit sk m) (μ : Digest.Mark) :
    ∀ h : Hash,
      evalWithAnswerFn h (markedLost sk μ) = false →
      (evalWithAnswerFn h (sub.run .sign (sk, m))).output = none →
      stopped (capDriver (jobPhys μ (visit sk m)) m (initialState sub .sign (sk, m))) 0 0 [] h = 1 := by
  intro h ok miss
  obtain ⟨p, hp, e⟩ := marked_pair sk μ h ok
  rw [← e]
  exact (gaveUpCap_iff_stopped (jobPhys (Signer.TopTokens.mark p) (visit sk m)) m
    (initialState sub .sign (sk, m)) h).mp (work.cover h p hp miss)

/-- Weighted per-mark bound `Pr[good_μ ∧ output = none] ≤ Pr[good_μ] * Phi(0, 0)`. -/
theorem cap_key_weighted {sk : SecretKey} {m : Message} {μ : Digest.Mark}
    (st : CapStageModel sub visit S sk m)
    (rows : HasCappedRows sub visit S sk m μ)
    (work : CapActualCover sub visit sk m) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (markedLost sk μ) (sub.run .sign (sk, m)))] ≤
      Pr[fun b => b = false | withRandomOracle (markedLost sk μ)] *
        ENNReal.ofReal (PhiR 0 0) := by
  let entry := initialState sub .sign (sk, m)
  let gate := markedLost sk μ
  obtain ⟨E, subE, okE, ⟨fp⟩⟩ := rows (pool entry ∪
    footprint (liftM (withKeyEvent gate (sub.run .sign (sk, m))) : OracleComp World _))
  have hpool : pool entry ⊆ E := fun _ h => subE (Finset.mem_union_left _ h)
  have hcov : footprint (liftM (withKeyEvent gate (sub.run .sign (sk, m))) :
      OracleComp World _) ⊆ E := fun _ h => subE (Finset.mem_union_right _ h)
  have hsep : ∀ q ∈ footprint (liftM gate : OracleComp World Bool),
      q ∉ Set.range (message entry) := by
    rintro q hq ⟨r, rfl⟩
    exact not_keyWord_message _ _ (footprint_of_qall _ _ (marked_words sk μ) _ hq)
  have hinBase : ∀ q ∈ footprint (liftM gate : OracleComp World Bool),
      ∀ hq : q ∈ E,
        (⟨q, hq⟩ : E) ∈ (tableReachOfGuarded (s := entry) (D := E) st.guarded st.compose).base :=
    fun q hq _ => Or.inl (footprint_of_qall _ _ (marked_words sk μ) q hq)
  exact cap_joint_weighted
    (tableReachOfGuarded (s := entry) (D := E) st.guarded st.compose)
    st.loaded hpool hcov hsep hinBase
    (fun h _ => visitReadsOfGuarded st.guarded st.compose μ h)
    (cap_active_rate st okE fp)
    (cap_conditioned work μ)

/-- Fixed-`(sk, m)` unconditioned joint sign-failure bound `< (58 / 10000) / 2 ^ 395`. -/
theorem cap_tail_fixed_lt (sk : SecretKey) (m : Message)
    (st : CapStageModel sub visit S sk m)
    (rows : ∀ μ : Digest.Mark, HasCappedRows sub visit S sk m μ)
    (work : CapActualCover sub visit sk m) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (capPlan.lost sk) (sub.run .sign (sk, m)))] <
      (58 / 10000 : ENNReal) / 2 ^ 395 :=
  cap_marks_joint_lt (Top.root Top.scanFull sk) markOf
    (fun μ => cap_key_weighted st (rows μ) work)

/-- Universal `< (58 / 10000) / 2 ^ 395` per-message joint tail for `capPlan.lost`
(definitionally identical to `KeygenTie.plan.lost`). -/
theorem cap_tail_lt
    (stage : ∀ sk m, CapStageModel sub visit S sk m)
    (rows : ∀ sk m μ, HasCappedRows sub visit S sk m μ)
    (work : ∀ sk m, CapActualCover sub visit sk m) :
    ∀ sk m,
      Pr[fun r => r.1 = false ∧ r.2.output = none |
        withRandomOracle (CostBound.joint (capPlan.lost sk) (sub.run .sign (sk, m)))] <
        (58 / 10000 : ENNReal) / 2 ^ 395 :=
  fun sk m => cap_tail_fixed_lt sk m (stage sk m) (rows sk m) (work sk m)

/-- Universal `≤ 1 / 2 ^ 395` per-message joint tail matching `SignLogComplete2752`. -/
theorem cap_tail_le
    (stage : ∀ sk m, CapStageModel sub visit S sk m)
    (rows : ∀ sk m μ, HasCappedRows sub visit S sk m μ)
    (work : ∀ sk m, CapActualCover sub visit sk m) :
    ∀ sk m,
      Pr[fun r => r.1 = false ∧ r.2.output = none |
        withRandomOracle (CostBound.joint (capPlan.lost sk) (sub.run .sign (sk, m)))] ≤
        (1 : ENNReal) / 2 ^ 395 :=
  fun sk m => ((cap_tail_lt stage rows work sk m).trans cap_ennreal_lt_one_div_395).le

/-- Assemble `FailureEvidence` for `sub` at `capPlan.lost` and `eK ≤ 2047 / 2 ^ 139`. -/
theorem cap_failure_evidence
    {model : ∀ sk : SecretKey, AverageSign (fun m => sub.run .sign (sk, m))}
    {eK : ENNReal}
    (stage : ∀ sk m, CapStageModel sub visit S sk m)
    (rows : ∀ sk m μ, HasCappedRows sub visit S sk m μ)
    (work : ∀ sk m, CapActualCover sub visit sk m)
    (hK : eK ≤ (2047 : ENNReal) / 2 ^ 139) :
    FailureEvidence sub model capPlan.lost eK :=
  cap_failures (cap_tail_lt stage rows work) hK

/-- Assemble full `AverageEvidence sub` at `lost = capPlan.lost` and `eK = 717 / 2 ^ 142`
combining `capPlan.lost_bound` and `cap_failure_evidence`. -/
def cap_average_evidence
    (model : ∀ sk : SecretKey, AverageSign (fun m => sub.run .sign (sk, m)))
    (DomK : SecretKey → Finset Query)
    (coversK : ∀ sk, footprint (liftM (capPlan.lost sk) : OracleComp World Bool) ⊆ DomK sk)
    (drawsK : ∀ sk, ∀ j : Site, Draw (DomK sk → BitVec 256) j)
    (onMissK : ∀ sk g, evalWithAnswerFn (extend (DomK sk) ∅ g) (capPlan.tree sk) = none →
      EmptyRoot (drawsK sk) g)
    (stage : ∀ sk m, CapStageModel sub visit S sk m)
    (rows : ∀ sk m μ, HasCappedRows sub visit S sk m μ)
    (work : ∀ sk m, CapActualCover sub visit sk m) :
    AverageEvidence sub where
  model := model
  lost := capPlan.lost
  eK := 717 / 2 ^ 142
  key := fun sk => capPlan.lost_bound sk (DomK sk) (coversK sk) (drawsK sk) (onMissK sk)
  failures := cap_failure_evidence stage rows work key_direct_le

end TailAssembly

#print axioms regionsApart
#print axioms regionsAddr
#print axioms noMsgR
#print axioms noSeedR
#print axioms common_disjoint
#print axioms noMsgC
#print axioms enlarge
#print axioms zones
#print axioms tableReachOfGuarded
#print axioms visitReadsOfGuarded
#print axioms StageLocations.toReplay
#print axioms word_scan
#print axioms lost_words
#print axioms marked_words
#print axioms marked_pair
#print axioms key_direct_le
#print axioms ActiveCappedRows.ofReadyPhys
#print axioms hasCappedRows_of_all
#print axioms CapActualCover.ofStopped
#print axioms CapStageModel.ofLocations
#print axioms cap_active_rate
#print axioms cap_conditioned
#print axioms cap_key_weighted
#print axioms cap_tail_fixed_lt
#print axioms cap_tail_lt
#print axioms cap_tail_le
#print axioms cap_failure_evidence
#print axioms cap_average_evidence

end
end Uniform2752.GiveUp.Phys.LogCapTail
