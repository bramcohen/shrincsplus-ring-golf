import ReaderBytes2752
import ReaderSupply2752
import Uniform2752ReaderService
import Uniform2754TransportBottomDriverUnderExact
import Uniform2754TransportBottomDriverTerminal
import Uniform2754TransportBottomDriverProjection
import Uniform2754TransportBottomDriverRecoveredStates
import Alias29ColumnAftermath
import Alias29ColumnCheckOk

/-! R9 `issueLog` and `signal` alignment (`Uniform2754WorkerThreeIssueLog.md`,
`ReaderGuards2752.md` §§1, 3, `ReaderSupply2752.descentK_reader`).

* `stepEvent`, `replayCore`, `ending_eq_replayCore`: chronological replay of a reverse event
  history into the eager digest core `Core Salt Message Answer` agrees identically with
  `Channel.ending` along any `L`-safe service run, while ignoring unframed (`frame q = none`)
  padding reads.
* `walk_reads`, `walk_unpack_pad_done`, `pad_real_done`, `priced_real_done`: on a winning run
  whose reached signing calls make at least `B + 1` hash queries (`3,115,009` at `B = 3,115,008`),
  both the `N`-step `pad` walk and the `(Q - 2)`-step `priced` walk reach `.done true` with the
  exact padded reverse history of `compile pg (underCap adv (Q - 2)) tp pk`, preserving the eager
  digest core `replayCore`.
* `player_eval_win`, `verify2752_reads_msg`: on a winning `compile` evaluation, every issued
  `.issue m v` event matches a `(m, v)` entry in the signing log, the forgery is fresh
  (`¬ log.Contains v.message v.signature`), and `images2752` verification queries
  `msg salt v.message` at the decoded signature salt.
* `issueLog_signal_of_history`, `signal_of_kept_2752`: combines `replayCore` visibility,
  `from_honest`, and `bytes_not_signed` (`ReaderBytes2752`) to discharge `Stopped.signal` and the
  `signal` premise of `descentK_reader` / `installedPath2752_gates`.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Projection
  (Coins Dig DigTab Starts frame frame_msg msg opening chosen askHash askSign
   askHash_ok askSign_ok empty_unsigned from_honest execute)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Channel
open Uniform2754.Compiler.Tape.ReaderService (reads pad unpack priced)
open _root_.Alias29.U2752 (images2752 SaltReader)
open _root_.Alias29.U2752.Verifier (Descriptors)
open _root_.Alias29.U2752.Verifier.Reference (Decoded candidate accepted_iff)
open _root_.Alias29.U2752.Verifier.Bind (BoundTo bytes_not_signed machinePrograms_verify_iff)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

/-! ### 1. Eager-core replay on reverse histories and `Channel.ending` alignment -/

section replay
attribute [local irreducible] frame msg

/-- One event's update on the eager digest core. -/
def stepEvent {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    (e : Event sz) (b : CoreState) : CoreState :=
  match e with
  | .read q _ =>
    match frame q with
    | some (z, m) => askHash d r T z m b
    | none => b
  | .issue m _ => askSign d r T m b

/-- Chronological replay of a newest-first (`History sz`) event list from `b`. -/
def replayCore {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab) :
    History sz → CoreState → CoreState
  | [], b => b
  | e :: es, b => stepEvent d r T e (replayCore d r T es b)

theorem replayCore_append {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    (es₁ es₂ : History sz) (b : CoreState) :
    replayCore d r T (es₁ ++ es₂) b = replayCore d r T es₁ (replayCore d r T es₂ b) := by
  induction es₁ with
  | nil => rfl
  | cons e es₁ ih => simp only [List.cons_append, replayCore, ih]

theorem stepEvent_plain {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    {q : Query} (hq : frame q = none) (v : BitVec 256) (b : CoreState) :
    stepEvent d r T (.read q v) b = b := by
  simp [stepEvent, hq]

theorem replayCore_replicate_plain {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    {j : Query} (hj : frame j = none) (v : BitVec 256) (k : ℕ) (b : CoreState) :
    replayCore d r T (List.replicate k (Event.read j v)) b = b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, replayCore, stepEvent_plain d r T hj, ih]

theorem stepEvent_later {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    (e : Event sz) {b : CoreState} (ok : TInv d r T b) :
    Later d r T b (stepEvent d r T e b) := by
  cases e with
  | read q _ =>
    unfold stepEvent
    cases hf : frame q with
    | none => exact Later.start ok
    | some zm => exact hash_later zm.1 zm.2 ok
  | issue m _ => exact sign_later m ok

theorem replayCore_later {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    (es : History sz) {b : CoreState} (ok : TInv d r T b) :
    Later d r T b (replayCore d r T es b) := by
  induction es with
  | nil => exact Later.start ok
  | cons e es ih =>
    exact ih.append (stepEvent_later d r T e ih.valid)

theorem stepEvent_signed {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    (e : Event sz) {b : CoreState} (ok : TInv d r T b) {m : Message} {z : Salt}
    (hs : IsSignedAt (stepEvent d r T e b) m z) :
    IsSignedAt b m z ∨ ∃ v, e = Event.issue m v ∧ chosen d r T m = some z := by
  cases e with
  | read q w =>
    unfold stepEvent at hs
    cases hf : frame q with
    | none => rw [hf] at hs; exact .inl hs
    | some zm =>
      rw [hf] at hs
      exact .inl ((askHash_ok d r T zm.1 zm.2 b ok).2.2.1 m z hs)
  | issue m' v =>
    rcases (askSign_ok d r T m' b ok).2.2 m z hs with h0 | ⟨rfl, hch⟩
    · exact .inl h0
    · exact .inr ⟨v, rfl, hch⟩

theorem replayCore_signed {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    (es : History sz) {b : CoreState} (ok : TInv d r T b) {m : Message} {z : Salt}
    (hs : IsSignedAt (replayCore d r T es b) m z) :
    IsSignedAt b m z ∨ ∃ v, Event.issue m v ∈ es ∧ chosen d r T m = some z := by
  induction es with
  | nil => exact .inl hs
  | cons e es ih =>
    have lat := replayCore_later d r T es ok
    rcases stepEvent_signed d r T e lat.valid hs with h0 | ⟨v, rfl, hch⟩
    · rcases ih h0 with hb | ⟨v, hmem, hch⟩
      · exact .inl hb
      · exact .inr ⟨v, List.mem_cons_of_mem _ hmem, hch⟩
    · exact .inr ⟨v, List.mem_cons_self, hch⟩

theorem replayCore_signed_empty {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    (es : History sz) {m : Message} {z : Salt}
    (hs : IsSignedAt (replayCore d r T es emptyCore) m z) :
    ∃ v, Event.issue m v ∈ es ∧ chosen d r T m = some z :=
  (replayCore_signed d r T es (tinv_empty d r T) hs).resolve_left (empty_unsigned m z)

theorem replayCore_seen_of_read {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    (es : History sz) {b : CoreState} (ok : TInv d r T b)
    {q : Query} {w : BitVec 256} {z : Salt} {m : Message} {yA : _root_.Alias29.Digest.Answer}
    (hmem : Event.read q w ∈ es) (hfr : frame q = some (z, m)) (hT : T (z, m) = some yA) :
    (z, m, yA) ∈ advSeen (replayCore d r T es b) ∨
      IsSignedAt (replayCore d r T es b) m z := by
  induction es with
  | nil => cases hmem
  | cons e es ih =>
    have lat := replayCore_later d r T es ok
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp only [replayCore, stepEvent, hfr]
      exact (askHash_ok d r T z m _ lat.valid).2.2.2 yA hT
    · have stepLat := stepEvent_later d r T e lat.valid
      rcases ih htail with hseen | hsig
      · exact .inl (stepLat.grows.seen _ hseen)
      · exact .inr (stepLat.grows.signed _ _ hsig)

/-- `Channel.track` computes `replayCore` of the `advance`-iterated reverse history. -/
theorem track_eq_replayCore {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab) (x : D → Label)
    (n L : ℕ) (t : Raw sz Bool) (es : History sz) (rel : D → Bool)
    (safe : t.Safe L) (b₀ : CoreState) :
    (c.track d r T x n L ((t, es), rel) (replayCore d r T es b₀)).1 =
      replayCore d r T ((advance x (c.service d r T))^[n] ((t, es), rel)).1.2 b₀ := by
  let svc := c.service d r T
  have hdone : ∀ (u : Bool) (es' : History sz) (rel' : D → Bool),
      advance x svc ((.done u, es'), rel') = ((.done u, es'), rel') := by
    intro u es' rel'
    have hm : (svc.machine (.done false)).merge ((.done u, es'), rel') = rel' := by
      funext j; change (rel' j || false) = rel' j; simp
    unfold advance PublicRun.step
    rw [hm]; rfl
  induction n generalizing t es rel L with
  | zero => rfl
  | succ n ih =>
    rw [c.track_step]
    cases t with
    | done u =>
      rw [Function.iterate_fixed (hdone u es rel)]
      rfl
    | ask q k =>
      have hm : (svc.machine (.done false)).merge ((.ask q k, es), rel) = rel := by
        funext j; change (rel j || false) = rel j; simp
      let v := PublicRun.visible x rel
      let a := (cached q es).getD (svc.answer es q v)
      have hadv : advance x svc ((.ask q k, es), rel) = ((k a, .read q a :: es), rel) := by
        unfold advance PublicRun.step
        rw [hm]; rfl
      rw [Function.iterate_succ_apply, hadv]
      change (c.tickAsk d r T x q (frame q) (c.track d r T x n) L k es rel
        (replayCore d r T es b₀)).1 = _
      cases hf : frame q with
      | some zm =>
        rcases zm with ⟨z, m⟩
        have ha : (cached q es).getD (c.fiber es q v (T (z, m))) = a := by
          unfold a svc Channel.service; simp [hf]
        simp only [Channel.tickAsk, ha]
        have hstep : askHash d r T z m (replayCore d r T es b₀) =
            replayCore d r T (.read q a :: es) b₀ := by
          simp [replayCore, stepEvent, hf]
        rw [hstep]
        exact ih (k a) (.read q a :: es) rel L (safe a)
      | none =>
        have ha : (cached q es).getD (c.other es q v) = a := by
          unfold a svc Channel.service; simp [hf]
        simp only [Channel.tickAsk, ha]
        have hstep : replayCore d r T es b₀ = replayCore d r T (.read q a :: es) b₀ := by
          simp [replayCore, stepEvent, hf]
        rw [hstep]
        exact ih (k a) (.read q a :: es) rel L (safe a)
    | sign m k =>
      cases L with
      | zero => exact False.elim safe
      | succ L =>
        let avail := fun j => rel j || c.grant es m j
        let a := c.payload es m (PublicRun.visible x avail) (opening d r T m)
        have hadv : advance x svc ((.sign m k, es), rel) =
            ((k a, .issue m a :: es), avail) := rfl
        rw [Function.iterate_succ_apply, hadv]
        change (c.tickSign d r T x m (c.track d r T x n) (L + 1) k es rel
          (replayCore d r T es b₀)).1 = _
        simp only [Channel.tickSign]
        have hstep : askSign d r T m (replayCore d r T es b₀) =
            replayCore d r T (.issue m a :: es) b₀ := rfl
        rw [hstep]
        exact ih (k a) (.issue m a :: es) avail L (safe a)

/-- `Channel.ending` from `emptyCore` equals `replayCore` of the `n`-step service run history. -/
theorem ending_eq_replayCore {sz : Sizes} {D : Type} (c : Channel sz D)
    (d : Dig) (r : Starts) (T : DigTab) (x : D → Label)
    (t : Raw sz Bool) (n L : ℕ) (safe : t.Safe L) :
    c.ending d r T x t [] (fun _ => false) n L emptyCore =
      replayCore d r T (((c.service d r T).machine t).run x n).1.2 emptyCore := by
  have heq : ∀ j : ℕ, ((c.service d r T).machine t).run x j =
      (advance x (c.service d r T))^[j] ((t, []), fun _ => false) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [PublicRun.run, ih, Function.iterate_succ_apply']
      rfl
  unfold Channel.ending
  rw [c.projects d r T x n L t [] (fun _ => false) emptyCore (tinv_empty d r T), heq n]
  exact track_eq_replayCore c d r T x n L t [] (fun _ => false) safe emptyCore

end replay

/-! ### 2. Padded-walk completion (`reads`, `pad`, `unpack`, `priced`) and core invariance -/

section padded
attribute [local irreducible] frame msg

theorem walk_add {sz : Sizes} {D : Type} (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz D) (s : Session sz × (D → Bool)) (a b : ℕ) :
    walk pg sk h p s (a + b) = walk pg sk h p (walk pg sk h p s a) b := by
  induction a generalizing s with
  | zero => simp [walk]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (follow pg sk h p s)

theorem walk_done_idle {sz : Sizes} {D : Type} (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz D) (b : Bool) (es : History sz) (rel : D → Bool) (n : ℕ) :
    (walk pg sk h p ((.done b, es), rel) n).1 = (.done b, es) := by
  induction n generalizing rel with
  | zero => rfl
  | succ n ih => exact ih _

theorem walk_reads {sz : Sizes} {D : Type} (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz D) (j : Query) (u : Raw sz Bool) (es : History sz)
    (rel : D → Bool) (a : ℕ) :
    (walk pg sk h p ((reads j u a, es), rel) a).1 =
      (u, List.replicate a (Event.read j (h j)) ++ es) := by
  have rep_snoc : ∀ (k : ℕ) (e : Event sz) (l : History sz),
      List.replicate k e ++ (e :: l) = List.replicate (k + 1) e ++ l := by
    intro k e l
    induction k with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]
  induction a generalizing es rel with
  | zero => simp [reads, walk]
  | succ a ih =>
    simp only [reads, walk, follow, honest]
    rw [ih (.read j (h j) :: es), rep_snoc]

private theorem reverse_replicate_eq {α : Type} (n : ℕ) (a : α) :
    (List.replicate n a).reverse = List.replicate n a := by
  have rep_snoc : ∀ k : ℕ, List.replicate k a ++ [a] = List.replicate (k + 1) a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.reverse_cons, ih, rep_snoc]

theorem unpack_reads {sz us : Sizes} (dec : Option (Signature us) → Option (Signature sz))
    (j : Query) (u : Raw sz Bool) (a : ℕ) :
    unpack dec (reads j u a) = reads j (unpack dec u) a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [reads, unpack, ih]

/-- Exact step count of a `B`-padded chronological event list. -/
def paddedLen {sz : Sizes} (B : ℕ) : List (Event sz) → ℕ
  | [] => 0
  | .read _ _ :: es => 1 + paddedLen B es
  | .issue _ _ :: es => (B + 1) + paddedLen B es

/-- Chronological padded event list corresponding to `unpack dec (pad j B t₀)`. -/
def padEvents {sz us : Sizes} (j : Query) (hj : BitVec 256) (B : ℕ)
    (signAns : Message → Option (Signature us)) : List (Event sz) → List (Event us)
  | [] => []
  | .read q v :: es => .read q v :: padEvents j hj B signAns es
  | .issue m _ :: es =>
    List.replicate B (.read j hj) ++ (.issue m (signAns m) :: padEvents j hj B signAns es)

theorem paddedLen_le_calls {sz : Sizes} {A : Type} (B : ℕ) (h : Hash)
    (pg : Programs sz) (sk : SecretKey) (t₀ : Raw sz A)
    (hB : ∀ m v, Event.issue m v ∈ (Raw.eval h pg sk t₀).2.2 →
      B + 1 ≤ calls h (pg .sign (sk, m))) :
    paddedLen B (Raw.eval h pg sk t₀).2.2 ≤ (Raw.eval h pg sk t₀).2.1 := by
  induction t₀ with
  | done a => simp [Raw.eval, paddedLen]
  | ask q next ih =>
    simp only [Raw.eval, paddedLen]
    have hsub := ih (h q) (fun m v hm => hB m v (List.mem_cons_of_mem _ hm))
    omega
  | sign m next ih =>
    simp only [Raw.eval, paddedLen]
    let v := evalWithAnswerFn h (pg .sign (sk, m))
    have hhead : B + 1 ≤ calls h (pg .sign (sk, m)) := hB m v List.mem_cons_self
    have hsub := ih v (fun m' v' hm' => hB m' v' (List.mem_cons_of_mem _ hm'))
    omega

theorem mem_read_padEvents {sz us : Sizes} (j : Query) (hj : BitVec 256) (B : ℕ)
    (signAns : Message → Option (Signature us)) {q : Query} {v : BitVec 256}
    {es : List (Event sz)} (hmem : Event.read q v ∈ es) :
    (Event.read q v : Event us) ∈ padEvents j hj B signAns es := by
  induction es with
  | nil => cases hmem
  | cons e es ih =>
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact List.mem_cons_self
    · cases e with
      | read _ _ => exact List.mem_cons_of_mem _ (ih htail)
      | issue _ _ =>
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (ih htail))

theorem replayCore_padEvents_reverse {sz us : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    {j : Query} (hj_fr : frame j = none) (hj : BitVec 256) (B : ℕ)
    (signAns : Message → Option (Signature us)) (es : List (Event sz)) (b : CoreState) :
    replayCore d r T (padEvents j hj B signAns es).reverse b =
      replayCore d r T es.reverse b := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | read q v =>
      simp only [padEvents, List.reverse_cons, replayCore_append, replayCore]
      exact ih (stepEvent d r T (Event.read q v) b)
    | issue m v =>
      have hrep : (List.replicate B (Event.read j hj : Event us)).reverse =
          List.replicate B (Event.read j hj) := reverse_replicate_eq _ _
      simp only [padEvents, List.reverse_append, List.reverse_cons, hrep,
        replayCore_append, replayCore, replayCore_replicate_plain d r T hj_fr]
      exact ih (askSign d r T m b)

theorem walk_unpack_pad_done {sz us : Sizes} {D : Type}
    (pg_sz : Programs sz) (pg_us : Programs us)
    (dec : Option (Signature us) → Option (Signature sz))
    (sk : SecretKey) (h : Hash) (p : Service us D) (j : Query) (B : ℕ)
    (hdec : ∀ m, dec (evalWithAnswerFn h (pg_us .sign (sk, m))) =
      evalWithAnswerFn h (pg_sz .sign (sk, m)))
    (t₀ : Raw sz Bool) (es : History us) (rel : D → Bool) (n : ℕ)
    (enough : paddedLen B (Raw.eval h pg_sz sk t₀).2.2 ≤ n) :
    (walk pg_us sk h p ((unpack dec (pad j B t₀), es), rel) n).1 =
      (.done (Raw.eval h pg_sz sk t₀).1,
        (padEvents j (h j) B (fun m => evalWithAnswerFn h (pg_us .sign (sk, m)))
          (Raw.eval h pg_sz sk t₀).2.2).reverse ++ es) := by
  induction t₀ generalizing es rel n with
  | done b =>
    exact walk_done_idle pg_us sk h p b es rel n
  | ask q k ih =>
    simp only [Raw.eval, paddedLen] at enough
    obtain ⟨n', rfl⟩ : ∃ n', n = 1 + n' := ⟨n - 1, by omega⟩
    rw [Nat.one_add]
    simp only [pad, unpack, walk, follow, honest, Raw.eval, padEvents,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (h q) (.read q (h q) :: es) _ n' (by omega)
  | sign m k ih =>
    simp only [Raw.eval, paddedLen] at enough
    obtain ⟨n', rfl⟩ : ∃ n', n = B + (1 + n') := ⟨n - (B + 1), by omega⟩
    simp only [pad, unpack_reads, unpack]
    rw [walk_add]
    generalize hsB : walk pg_us sk h p
      ((reads j (.sign m fun v => unpack dec (pad j B (k (dec v)))) B, es), rel) B = sB
    have hB1 : sB.1 = (.sign m (fun v => unpack dec (pad j B (k (dec v)))),
        List.replicate B (Event.read j (h j)) ++ es) := by
      rw [← hsB]
      exact walk_reads pg_us sk h p j _ es rel B
    rcases sB with ⟨sB_sess, sB_rel⟩
    dsimp only at hB1
    rw [hB1, Nat.one_add]
    simp only [walk, follow, honest]
    let v_us := evalWithAnswerFn h (pg_us .sign (sk, m))
    rw [hdec m]
    have hih := ih (evalWithAnswerFn h (pg_sz .sign (sk, m)))
      (.issue m v_us :: (List.replicate B (Event.read j (h j)) ++ es))
      (fun i => sB_rel i || p.offer (.sign m (fun v => unpack dec (pad j B (k (dec v)))),
        List.replicate B (Event.read j (h j)) ++ es) i) n' (by omega)
    rw [hih]
    have hrep : (List.replicate B (Event.read j (h j) : Event us)).reverse =
        List.replicate B (Event.read j (h j)) := reverse_replicate_eq _ _
    simp only [Raw.eval, padEvents, List.reverse_append, List.reverse_cons, hrep,
      List.append_assoc, List.singleton_append]

/-- Padded `pad j B (compile …)` completion in `N` steps (`N = Q - 6` at `floor ≥ 6`). -/
theorem pad_real_done {sz : Sizes} {D : Type}
    (pg : Programs sz) (sk : SecretKey) (h : Hash) (p : Service sz D)
    (tp : Coins) (adv : Adversary sz) (pk : PublicKey) (j : Query) (B Q N : ℕ)
    (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (floor : 3 ≤ calls h (pg .keygen sk))
    (low : ∀ m, 1 ≤ calls h (pg .sign (sk, m)))
    (hQ : Q ≤ calls h (pg .keygen sk) + N)
    (win : let r := execute h tp (count (after pg sk adv) 0) 0
           r.1 = true ∧ r.2 ≤ Q)
    (hB : ∀ m v, Event.issue m v ∈
      (Raw.eval h pg sk (compile pg (underCap adv (Q - 2)) tp pk)).2.2 →
      B + 1 ≤ calls h (pg .sign (sk, m))) :
    let t₀ := compile pg (underCap adv (Q - 2)) tp pk
    (real pg sk h p (unpack id (pad j B t₀)) N).1 =
      (.done true,
        (padEvents j (h j) B (fun m => evalWithAnswerFn h (pg .sign (sk, m)))
          (Raw.eval h pg sk t₀).2.2).reverse) := by
  intro t₀
  have win' : let r := execute h tp (count (after pg sk (underCap adv (Q - 2))) 0) 0
              r.1 = true ∧ r.2 ≤ Q := by
    rw [under_exact pg h tp sk adv pk Q kg floor low win]
    exact win
  have hce := compile_eq pg h tp sk (underCap adv (Q - 2)) pk kg
  dsimp only at hce
  change _ at win'
  rw [hce] at win'
  have hlen : paddedLen B (Raw.eval h pg sk t₀).2.2 ≤ N := by
    have hp := paddedLen_le_calls B h pg sk t₀ hB
    omega
  unfold real
  have hw := walk_unpack_pad_done pg pg id sk h p j B (fun _ => rfl) t₀ [] (fun _ => false) N hlen
  rw [hw, win'.1, List.append_nil]

/-- `unpack id u = u` for same-size raw trees. -/
theorem unpack_id {sz : Sizes} (u : Raw sz Bool) : unpack (id : Option (Signature sz) → _) u = u := by
  induction u with
  | done => rfl
  | ask _ _ ih => simp only [unpack]; congr; funext v; exact ih v
  | sign _ _ ih => simp only [unpack, id]; congr; funext v; exact ih v

/-- `priced` completion in `Q - 2` steps (`Uniform2752ReaderService.priced` at `B = 3,115,008`). -/
theorem priced_real_done {sz us : Sizes} {D : Type}
    (pg_sz : Programs sz) (pg_us : Programs us)
    (dec : Option (Signature us) → Option (Signature sz))
    (sk : SecretKey) (h : Hash) (p : Service us D)
    (tp : Coins) (adv : Adversary sz) (pk : PublicKey) (j : Query) (Q : ℕ)
    (kg : evalWithAnswerFn h (pg_sz .keygen sk) = some pk)
    (floor6 : 6 ≤ calls h (pg_sz .keygen sk))
    (low : ∀ m, 1 ≤ calls h (pg_sz .sign (sk, m)))
    (hdec : ∀ m, dec (evalWithAnswerFn h (pg_us .sign (sk, m))) =
      evalWithAnswerFn h (pg_sz .sign (sk, m)))
    (win : let r := execute h tp (count (after pg_sz sk adv) 0) 0
           r.1 = true ∧ r.2 ≤ Q)
    (hB : ∀ m v, Event.issue m v ∈
      (Raw.eval h pg_sz sk (compile pg_sz (underCap adv (Q - 2)) tp pk)).2.2 →
      3115009 ≤ calls h (pg_sz .sign (sk, m))) :
    let t₀ := compile pg_sz (underCap adv (Q - 2)) tp pk
    (real pg_us sk h p (priced j dec pg_sz adv tp pk (Q - 2)) (Q - 2)).1 =
      (.done true,
        (padEvents j (h j) 3115008 (fun m => evalWithAnswerFn h (pg_us .sign (sk, m)))
          (Raw.eval h pg_sz sk t₀).2.2).reverse ++
          List.replicate 4 (Event.read j (h j))) := by
  intro t₀
  have win' : let r := execute h tp (count (after pg_sz sk (underCap adv (Q - 2))) 0) 0
              r.1 = true ∧ r.2 ≤ Q := by
    rw [under_exact pg_sz h tp sk adv pk Q kg (by omega) low win]
    exact win
  have hce := compile_eq pg_sz h tp sk (underCap adv (Q - 2)) pk kg
  dsimp only at hce
  rw [hce] at win'
  have hQ6 : 6 ≤ Q := by omega
  have hsplit : Q - 2 = 4 + (Q - 6) := by omega
  have hlen : paddedLen 3115008 (Raw.eval h pg_sz sk t₀).2.2 ≤ Q - 6 := by
    have hp := paddedLen_le_calls 3115008 h pg_sz sk t₀ hB
    omega
  unfold priced real
  rw [hsplit, walk_add]
  generalize hs4 : walk pg_us sk h p
    ((reads j (unpack dec (pad j 3115008 t₀)) 4, []), fun _ => false) 4 = s4
  have h4 : s4.1 = (unpack dec (pad j 3115008 t₀), List.replicate 4 (Event.read j (h j))) := by
    rw [← hs4]
    simpa using walk_reads pg_us sk h p j (unpack dec (pad j 3115008 t₀)) [] (fun _ => false) 4
  rcases s4 with ⟨s4_sess, s4_rel⟩
  dsimp only at h4
  rw [h4]
  have hw := walk_unpack_pad_done pg_sz pg_us dec sk h p j 3115008 hdec t₀
    (List.replicate 4 (Event.read j (h j))) s4_rel (Q - 6) hlen
  rw [hw, win'.1]

end padded

/-! ### 3. Signing-log and verifier-query extraction from `compile` -/

section extract
attribute [local irreducible] frame msg

theorem hash_eval_no_issue {sz : Sizes} {A B : Type} (h : Hash) (pg : Programs sz) (sk : SecretKey)
    (fin : A → Raw sz B) (a : OracleComp HashSpec A) {m : Message} {v : Option (Signature sz)} :
    Event.issue m v ∈ (Raw.eval h pg sk (hashTree fin a)).2.2 ↔
      Event.issue m v ∈ (Raw.eval h pg sk (fin (evalWithAnswerFn h a))).2.2 := by
  induction a using OracleComp.inductionOn with
  | pure x => simp [hashTree]
  | query_bind q k ih =>
    simp only [hashTree, OracleComp.construct_query_bind, Raw.eval, evalWithAnswerFn_bind,
      List.mem_cons, reduceCtorEq, false_or]
    exact ih (h q)

theorem hash_eval_read_sub {sz : Sizes} {A B C : Type} (h : Hash) (pg : Programs sz) (sk : SecretKey)
    (fin₁ : A → Raw sz B) (fin₂ : A → Raw sz C) (a : OracleComp HashSpec A)
    (hfin : ∀ x, (Raw.eval h pg sk (fin₁ x)).2.2 = [])
    {q : Query} {w : BitVec 256}
    (hm : Event.read q w ∈ (Raw.eval h pg sk (hashTree fin₁ a)).2.2) :
    Event.read q w ∈ (Raw.eval h pg sk (hashTree fin₂ a)).2.2 := by
  induction a using OracleComp.inductionOn with
  | pure x =>
    simp only [hashTree, OracleComp.construct_pure, hfin x] at hm
    cases hm
  | query_bind q' k ih =>
    simp only [hashTree, OracleComp.construct_query_bind, Raw.eval, List.mem_cons] at hm ⊢
    rcases hm with hhead | htail
    · exact .inl hhead
    · exact .inr (ih (h q') htail)

theorem hashTree_bind {sz : Sizes} {A B C : Type} (fin : B → Raw sz C)
    (a : OracleComp HashSpec A) (k : A → OracleComp HashSpec B) :
    hashTree fin (a >>= k) = hashTree (fun x => hashTree fin (k x)) a := by
  induction a using OracleComp.inductionOn with
  | pure x => simp [hashTree]
  | query_bind q f ih =>
    simp only [bind_assoc, hashTree, OracleComp.construct_query_bind]
    congr; funext v; exact ih v

theorem evalWithAnswerFn_eq_of_not_read {sz : Sizes} {A : Type}
    (h h' : Hash) (pg : Programs sz) (sk : SecretKey) (q₀ : Query)
    (hagree : ∀ q, q ≠ q₀ → (h' q : BitVec 256) = (h q : BitVec 256))
    (a : OracleComp HashSpec A)
    (hnot : Event.read q₀ (h q₀) ∉
      (Raw.eval h pg sk (hashTree (fun _ => Raw.done false) a)).2.2) :
    evalWithAnswerFn h' a = evalWithAnswerFn h a := by
  induction a using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q k ih =>
    simp only [hashTree, OracleComp.construct_query_bind, Raw.eval, List.mem_cons, not_or] at hnot
    have hne : q ≠ q₀ := by
      rintro rfl
      exact hnot.1 rfl
    have hq : (h' q : BitVec 256) = (h q : BitVec 256) := hagree q hne
    simp only [evalWithAnswerFn_bind]
    change evalWithAnswerFn h' (k (h' q)) = evalWithAnswerFn h (k (h q))
    rw [hq]
    exact ih (h q) hnot.2

abbrev LogEntry (sz : Sizes) := (a : Message) × (SigningSpec sz).Range a

theorem playerTree_events {sz : Sizes} {A B : Type}
    (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
    (f : A → SigningLog sz → Raw sz B)
    (p : OracleComp (Interface sz) A) (u i : ℕ) (log : SigningLog sz) :
    let a := replay pg h tp sk p u i
    let b := Raw.eval h pg sk (playerTree tp f p i log)
    let t := Raw.eval h pg sk (f a.1.1 (log ++ a.1.2))
    (∀ m v, Event.issue m v ∈ b.2.2 ↔
      (⟨m, v⟩ : LogEntry sz) ∈ a.1.2 ∨ Event.issue m v ∈ t.2.2) ∧
    (∀ q w, Event.read q w ∈ t.2.2 → Event.read q w ∈ b.2.2) := by
  induction p using OracleComp.inductionOn generalizing u i log with
  | pure x =>
    simp [playerTree, replay]
  | query_bind q k ih =>
    simp only [replay, playerTree, OracleComp.construct_query_bind]
    cases q with
    | inl q =>
      cases q with
      | inl n =>
        simpa only [reply, List.nil_append] using ih (coin tp i n) u (i + 1) log
      | inr j =>
        simp only [reply, Raw.eval, List.nil_append]
        have sub := ih (h j) (u + 1) i log
        refine ⟨fun m v => ?_, fun q' w hqw => List.mem_cons_of_mem _ (sub.2 q' w hqw)⟩
        simp only [List.mem_cons, reduceCtorEq, false_or]
        exact sub.1 m v
    | inr m =>
      let ans := evalWithAnswerFn h (pg .sign (sk, m))
      simp only [reply, Raw.eval, ← List.append_assoc]
      have sub := ih ans (u + calls h (pg .sign (sk, m))) i (log ++ [⟨m, ans⟩])
      refine ⟨fun m' v' => ?_, fun q' w hqw => List.mem_cons_of_mem _ (sub.2 q' w hqw)⟩
      simp only [List.mem_cons, Event.issue.injEq, List.singleton_append, Sigma.mk.inj_iff,
        heq_eq_eq]
      rw [sub.1 m' v', ← or_assoc]
      exact or_congr_left ⟨fun h1 => h1.imp_left (fun ⟨e1, e2⟩ => ⟨e1.symm, e2.symm⟩),
        fun h1 => h1.imp_left (fun ⟨e1, e2⟩ => ⟨e1.symm, e2.symm⟩)⟩

theorem replay_log_ans {sz : Sizes} {A : Type}
    (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
    (p : OracleComp (Interface sz) A) (u i : ℕ) :
    ∀ {m : Message} {v : Option (Signature sz)},
      (⟨m, v⟩ : LogEntry sz) ∈ (replay pg h tp sk p u i).1.2 →
      v = evalWithAnswerFn h (pg .sign (sk, m)) := by
  induction p using OracleComp.inductionOn generalizing u i with
  | pure _ => intro _ _ hm; cases hm
  | query_bind q k ih =>
    simp only [replay, OracleComp.construct_query_bind]
    cases q with
    | inl q =>
      cases q with
      | inl n =>
        simp only [reply, List.nil_append]
        exact ih (coin tp i n) u (i + 1)
      | inr j =>
        simp only [reply, List.nil_append]
        exact ih (h j) (u + 1) i
    | inr m₀ =>
      intro m v hm
      simp only [reply, List.singleton_append, List.mem_cons, Sigma.mk.inj_iff, heq_eq_eq] at hm
      rcases hm with ⟨rfl, rfl⟩ | htail
      · rfl
      · exact ih _ _ _ htail

/-- Winning `compile` decomposition: extracts `(v, log)`, freshness, log-to-issue equivalence,
and inclusion of every verifier hash read in `(Raw.eval …).2.2`. -/
theorem player_eval_win {sz : Sizes}
    (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
    (adv' : Adversary sz) (pk : PublicKey)
    (hwin : (Raw.eval h pg sk (compile pg adv' tp pk)).1 = true) :
    let u := calls h (pg .keygen sk)
    let z := replay pg h tp sk (adv' pk) u 0
    ∃ v : Forgery sz,
      z.1.1 = some v ∧
      z.1.2.WithinLifetime ∧
      ¬ z.1.2.Contains v.message v.signature ∧
      (evalWithAnswerFn h (pg .verify (v.message, pk, v.signature))).isSome = true ∧
      (∀ m s, Event.issue m s ∈ (Raw.eval h pg sk (compile pg adv' tp pk)).2.2 ↔
        (⟨m, s⟩ : LogEntry sz) ∈ z.1.2) ∧
      (∀ m s, (⟨m, s⟩ : LogEntry sz) ∈ z.1.2 →
        s = evalWithAnswerFn h (pg .sign (sk, m))) ∧
      (∀ q w, Event.read q w ∈
        (Raw.eval h pg sk
          (hashTree (fun _ => Raw.done false) (pg .verify (v.message, pk, v.signature)))).2.2 →
        Event.read q w ∈ (Raw.eval h pg sk (compile pg adv' tp pk)).2.2) := by
  intro u z
  have pe := player_eval pg h tp sk (finish pg pk) (adv' pk) u 0 []
  have pev := playerTree_events pg h tp sk (finish pg pk) (adv' pk) u 0 []
  simp only [List.nil_append] at pe pev
  change (Raw.eval h pg sk (compile pg adv' tp pk)).1 =
    (Raw.eval h pg sk (finish pg pk z.1.1 z.1.2)).1 at pe
  rw [pe.1] at hwin
  cases hv : z.1.1 with
  | none =>
    rw [hv] at hwin
    simp [finish, Raw.eval] at hwin
  | some v =>
    rw [hv] at hwin pev
    have hev := (hash_eval h pg sk
      (fun ok => Raw.done (decide z.1.2.WithinLifetime && ok))
      (checkForgery pg pk z.1.2 v)).1
    dsimp only [finish] at hwin
    rw [hev] at hwin
    simp only [Raw.eval, checkForgery, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      Bool.and_eq_true, decide_eq_true_eq] at hwin
    refine ⟨v, rfl, hwin.1, hwin.2.2, hwin.2.1, ?_, fun m s hm => replay_log_ans pg h tp sk _ u 0 hm, ?_⟩
    · intro m s
      rw [pev.1 m s]
      have hno : Event.issue m s ∉ (Raw.eval h pg sk (finish pg pk (some v) z.1.2)).2.2 := by
        dsimp only [finish]
        rw [hash_eval_no_issue]
        simp [Raw.eval]
      exact ⟨fun h1 => h1.resolve_right hno, Or.inl⟩
    · intro q w hqw
      apply pev.2 q w
      dsimp only [finish]
      unfold checkForgery
      rw [hashTree_bind]
      exact hash_eval_read_sub h pg sk _ _ _ (fun _ => rfl) hqw

theorem not_good_allOnes : ¬ _root_.Uniform2752.Digest.good (BitVec.allOnes 256) := by decide

def poisonHash (h : Hash) (q₀ : Query) : Hash :=
  fun q => if q = q₀ then (BitVec.allOnes 256 : BitVec 256) else (h q : BitVec 256)

/-- An accepted `images2752` verification always emits `.read (msg salt m) (h (msg salt m))`
at the unique decoded signature salt. -/
theorem verify2752_reads_msg (h : Hash) (sk : SecretKey)
    (m : Message) (pk : PublicKey) (bytes : Bytes 2752)
    (ver : (evalWithAnswerFn h
      (machinePrograms images2752 .verify (m, pk, bytes))).isSome = true) :
    ∃ d_dec : Decoded h m,
      d_dec.encode = bytes ∧
      candidate h d_dec.digest d_dec.fields pk = some pk ∧
      let s_salt : Salt := ((d_dec.fields.salt.val : Nat) : Salt)
      Event.read (msg s_salt m) (h (msg s_salt m)) ∈
        (Raw.eval h (machinePrograms images2752) sk
          (hashTree (fun _ => Raw.done false)
            (machinePrograms images2752 .verify (m, pk, bytes)))).2.2 := by
  have ok := (machinePrograms_verify_iff h m pk bytes).mp ver
  obtain ⟨d_dec, ⟨henc, hcand⟩, _⟩ := accepted_iff.mp ok
  refine ⟨d_dec, henc, hcand, ?_⟩
  intro s_salt
  let q₀ := msg (SaltReader.salt bytes 0 64 64 28) m
  have hq₀ : q₀ = msg s_salt m := by
    unfold q₀ s_salt
    rw [← henc]
    exact congrArg (fun z => msg z m) (_root_.Alias29.U2752.Verifier.Locate.salt_pack_cast d_dec.fields)
  rw [← hq₀]
  by_contra hnot
  let h' := poisonHash h q₀
  have hsame := evalWithAnswerFn_eq_of_not_read h h' (machinePrograms images2752) sk q₀
    (fun q hne => by simp [h', poisonHash, hne])
    (machinePrograms images2752 .verify (m, pk, bytes)) hnot
  have ver' : (evalWithAnswerFn h'
      (machinePrograms images2752 .verify (m, pk, bytes))).isSome = true := by
    rwa [hsame]
  have ok' := (machinePrograms_verify_iff h' m pk bytes).mp ver'
  have hans : _root_.Alias29.U2752.Verifier.Locate.answer h' (m, pk, bytes) = BitVec.allOnes 256 := by
    change h' q₀ = BitVec.allOnes 256
    simp [h', poisonHash]
  have hbad : ¬ _root_.Uniform2752.Digest.good
      (_root_.Alias29.U2752.Verifier.Locate.answer h' (m, pk, bytes)) := by
    rw [hans]; exact not_good_allOnes
  have hrej := _root_.Alias29.U2752.Verifier.Locate.rejected
    _root_.Alias29.U2752.Keygen.Image2752.image _root_.Alias29.U2752.Signer.image (m, pk, bytes) h' hbad
  change evalWithAnswerFn h' (images2752.run .verify (m, pk, bytes)) = ⟨none, 219, 1⟩ at hrej
  rw [hrej] at ok'
  cases ok'

end extract

/-! ### 4. Core `issueLog` signal and full 2,752 reader `signal` witness -/

section signal
attribute [local irreducible] frame msg

/-- Pure `issueLog` bridge: an unsigned message query in `es` whose table entry `yA` is covered
at `(replayCore (config g) r T es emptyCore).sd` fires `Stopped.signal`. -/
theorem issueLog_signal_of_history {sz : Sizes}
    (g : Stopped.Game _root_.Alias29.Digest.Answer) (r : Starts) (T : DigTab)
    (es : History sz) (s_salt : Salt) (m : Message) (yA : _root_.Alias29.Digest.Answer)
    (hread : ∃ w, Event.read (msg s_salt m) w ∈ es)
    (hT : T (s_salt, m) = some yA)
    (hcov : g.covered (replayCore (config g) r T es emptyCore).sd yA)
    (hunsig : ¬ IsSignedAt (replayCore (config g) r T es emptyCore) m s_salt) :
    Stopped.signal g (replayCore (config g) r T es emptyCore) := by
  obtain ⟨w, hw⟩ := hread
  let c_end := replayCore (config g) r T es emptyCore
  have hseen : (s_salt, m, yA) ∈ advSeen c_end :=
    (replayCore_seen_of_read (config g) r T es (tinv_empty (config g) r T) hw
      (frame_msg s_salt m) hT).resolve_right hunsig
  exact ⟨(s_salt, m, yA), hseen, fun khon => hunsig (from_honest c_end m s_salt yA khon), hcov⟩

/-- End-to-end R9 `signal` witness on `images2752` for the `N`-step `pad` walk:
combines walk agreement, `pad_real_done`, `player_eval_win`, `verify2752_reads_msg`,
`bytes_not_signed` (`ReaderBytes2752`), and `issueLog_signal_of_history`. -/
theorem signal_of_kept_pad_2752 {D : Type}
    (sk : SecretKey) (h : Hash) (p : Service images2752.sizes D)
    (x : D → Label) (tp : Coins) (adv : Adversary images2752.sizes) (pk : PublicKey)
    (j : Query) (B Q N : ℕ)
    (g : Stopped.Game _root_.Alias29.Digest.Answer) (r : Starts) (T : DigTab)
    (hj_fr : frame j = none)
    (kg : evalWithAnswerFn h (machinePrograms images2752 .keygen sk) = some pk)
    (floor : 3 ≤ calls h (machinePrograms images2752 .keygen sk))
    (low : ∀ m, 1 ≤ calls h (machinePrograms images2752 .sign (sk, m)))
    (hQ : Q ≤ calls h (machinePrograms images2752 .keygen sk) + N)
    (win : let res := execute h tp (count (after (machinePrograms images2752) sk adv) 0) 0
           res.1 = true ∧ res.2 ≤ Q)
    (hB : ∀ m v, Event.issue m v ∈
      (Raw.eval h (machinePrograms images2752) sk
        (compile (machinePrograms images2752) (underCap adv (Q - 2)) tp pk)).2.2 →
      B + 1 ≤ calls h (machinePrograms images2752 .sign (sk, m)))
    (ag : ∀ i ≤ N,
      real (machinePrograms images2752) sk h p
        (unpack id (pad j B (compile (machinePrograms images2752) (underCap adv (Q - 2)) tp pk))) i =
      ((p.machine (unpack id (pad j B
        (compile (machinePrograms images2752) (underCap adv (Q - 2)) tp pk)))).run x i))
    (hbind_kept : ∀ (m : Message) (z_salt : Salt),
      chosen (config g) r T m = some z_salt →
      (⟨m, evalWithAnswerFn h (machinePrograms images2752 .sign (sk, m))⟩ :
        LogEntry images2752.sizes) ∈
        (replay (machinePrograms images2752) h tp sk (underCap adv (Q - 2) pk)
          (calls h (machinePrograms images2752 .keygen sk)) 0).1.2 →
      ∃ b₀ : Bytes 2752,
        evalWithAnswerFn h (machinePrograms images2752 .sign (sk, m)) = some b₀ ∧
        ∀ d_dec : Decoded h m,
          ((d_dec.fields.salt.val : Nat) : Salt) = z_salt →
          candidate h d_dec.digest d_dec.fields pk = some pk →
          ∃ s₀ : _root_.Alias29.U2752.Wire.Sig2752 (Descriptors.profileIndex d_dec.digest),
            _root_.Alias29.U2752.Wire.pack s₀ = b₀ ∧ BoundTo d_dec pk s₀)
    (hcov_kept : ∀ (m : Message) (d_dec : Decoded h m),
      candidate h d_dec.digest d_dec.fields pk = some pk →
      ∃ yA : _root_.Alias29.Digest.Answer,
        T (((d_dec.fields.salt.val : Nat) : Salt), m) = some yA ∧
        g.covered
          (replayCore (config g) r T
            (((p.machine (unpack id (pad j B
              (compile (machinePrograms images2752) (underCap adv (Q - 2)) tp pk)))).run x N).1.2)
            emptyCore).sd
          yA) :
    Stopped.signal g
      (replayCore (config g) r T
        (((p.machine (unpack id (pad j B
          (compile (machinePrograms images2752) (underCap adv (Q - 2)) tp pk)))).run x N).1.2)
        emptyCore) := by
  let pg := machinePrograms images2752
  let adv' := underCap adv (Q - 2)
  let t₀ := compile pg adv' tp pk
  let t := unpack id (pad j B t₀)
  have hpad := pad_real_done pg sk h p tp adv pk j B Q N kg floor low hQ win hB
  dsimp only at hpad
  have hrun_hist : (((p.machine t).run x N).1.2) =
      (padEvents j (h j) B (fun m => evalWithAnswerFn h (pg .sign (sk, m)))
        (Raw.eval h pg sk t₀).2.2).reverse := by
    rw [← ag N le_rfl]
    exact congrArg Prod.snd hpad
  have hcore_eq :
      replayCore (config g) r T (((p.machine t).run x N).1.2) emptyCore =
      replayCore (config g) r T (Raw.eval h pg sk t₀).2.2.reverse emptyCore := by
    rw [hrun_hist]
    exact replayCore_padEvents_reverse (config g) r T hj_fr (h j) B _ _ emptyCore
  have win' : let res := execute h tp (count (after pg sk adv') 0) 0
              res.1 = true ∧ res.2 ≤ Q := by
    rw [under_exact pg h tp sk adv pk Q kg floor low win]
    exact win
  have hce := compile_eq pg h tp sk adv' pk kg
  dsimp only at hce
  rw [hce] at win'
  obtain ⟨v, _, _, novel, ver, hiss, hans, hvread⟩ :=
    player_eval_win pg h tp sk adv' pk win'.1
  obtain ⟨d_dec, henc, hcand, hmsg_read⟩ :=
    verify2752_reads_msg h sk v.message pk v.signature ver
  let s_salt : Salt := ((d_dec.fields.salt.val : Nat) : Salt)
  obtain ⟨yA, hTy, hcov⟩ := hcov_kept v.message d_dec hcand
  have hread_run : ∃ w, Event.read (msg s_salt v.message) w ∈ (((p.machine t).run x N).1.2) := by
    refine ⟨h (msg s_salt v.message), ?_⟩
    rw [hrun_hist, List.mem_reverse]
    exact mem_read_padEvents j (h j) B _ (hvread _ _ hmsg_read)
  refine issueLog_signal_of_history g r T (((p.machine t).run x N).1.2) s_salt v.message yA
    hread_run hTy hcov ?_
  intro hsig
  rw [hcore_eq] at hsig
  obtain ⟨v_opt, hmem_rev, hch⟩ := replayCore_signed_empty (config g) r T _ hsig
  have hmem_ev : Event.issue v.message v_opt ∈ (Raw.eval h pg sk t₀).2.2 :=
    List.mem_reverse.mp hmem_rev
  have hmem_log := (hiss v.message v_opt).mp hmem_ev
  have hv_eq := hans v.message v_opt hmem_log
  rw [hv_eq] at hmem_log
  obtain ⟨b₀, hb₀, hbind_all⟩ := hbind_kept v.message s_salt hch hmem_log
  rw [hb₀] at hmem_log
  have hcont : (replay pg h tp sk (adv' pk) (calls h (pg .keygen sk)) 0).1.2.Contains
      v.message b₀ := ⟨⟨v.message, some b₀⟩, hmem_log, rfl, rfl⟩
  exact bytes_not_signed novel ver ⟨b₀, hcont, fun d' henc' hcand' => by
    have hd_eq : d' = d_dec := Decoded.injective (henc'.trans henc.symm)
    subst hd_eq
    exact hbind_all d' rfl hcand'⟩

/-- End-to-end R9 `signal` witness on `images2752` for the `(Q - 2)`-step `priced` walk,
identifying the terminal `Channel.ending` core directly. -/
theorem signal_of_kept_priced_2752 {us : Sizes} {D : Type}
    (pg_us : Programs us) (dec : Option (Signature us) → Option (Signature images2752.sizes))
    (sk : SecretKey) (h : Hash) (c : Channel us D) (x : D → Label)
    (tp : Coins) (adv : Adversary images2752.sizes) (pk : PublicKey)
    (j : Query) (Q L : ℕ)
    (g : Stopped.Game _root_.Alias29.Digest.Answer) (r : Starts) (T : DigTab)
    (perm : Stopped.permitted (Q - 2) L)
    (hj_fr : frame j = none)
    (kg : evalWithAnswerFn h (machinePrograms images2752 .keygen sk) = some pk)
    (floor6 : 6 ≤ calls h (machinePrograms images2752 .keygen sk))
    (low : ∀ m, 1 ≤ calls h (machinePrograms images2752 .sign (sk, m)))
    (hdec : ∀ m, dec (evalWithAnswerFn h (pg_us .sign (sk, m))) =
      evalWithAnswerFn h (machinePrograms images2752 .sign (sk, m)))
    (win : let res := execute h tp (count (after (machinePrograms images2752) sk adv) 0) 0
           res.1 = true ∧ res.2 ≤ Q)
    (hB : ∀ m v, Event.issue m v ∈
      (Raw.eval h (machinePrograms images2752) sk
        (compile (machinePrograms images2752) (underCap adv (Q - 2)) tp pk)).2.2 →
      3115009 ≤ calls h (machinePrograms images2752 .sign (sk, m)))
    (ag : ∀ i ≤ Q - 2,
      real pg_us sk h (c.service (config g) r T)
        (priced j dec (machinePrograms images2752) adv tp pk (Q - 2)) i =
      (((c.service (config g) r T).machine
        (priced j dec (machinePrograms images2752) adv tp pk (Q - 2))).run x i))
    (hbind_kept : ∀ (m : Message) (z_salt : Salt),
      chosen (config g) r T m = some z_salt →
      (⟨m, evalWithAnswerFn h (machinePrograms images2752 .sign (sk, m))⟩ :
        LogEntry images2752.sizes) ∈
        (replay (machinePrograms images2752) h tp sk (underCap adv (Q - 2) pk)
          (calls h (machinePrograms images2752 .keygen sk)) 0).1.2 →
      ∃ b₀ : Bytes 2752,
        evalWithAnswerFn h (machinePrograms images2752 .sign (sk, m)) = some b₀ ∧
        ∀ d_dec : Decoded h m,
          ((d_dec.fields.salt.val : Nat) : Salt) = z_salt →
          candidate h d_dec.digest d_dec.fields pk = some pk →
          ∃ s₀ : _root_.Alias29.U2752.Wire.Sig2752 (Descriptors.profileIndex d_dec.digest),
            _root_.Alias29.U2752.Wire.pack s₀ = b₀ ∧ BoundTo d_dec pk s₀)
    (hcov_kept : ∀ (m : Message) (d_dec : Decoded h m),
      candidate h d_dec.digest d_dec.fields pk = some pk →
      ∃ yA : _root_.Alias29.Digest.Answer,
        T (((d_dec.fields.salt.val : Nat) : Salt), m) = some yA ∧
        g.covered
          (c.ending (config g) r T x
            (priced j dec (machinePrograms images2752) adv tp pk (Q - 2))
            [] (fun _ => false) (Q - 2) L emptyCore).sd
          yA) :
    Stopped.signal g
      (c.ending (config g) r T x
        (priced j dec (machinePrograms images2752) adv tp pk (Q - 2))
        [] (fun _ => false) (Q - 2) L emptyCore) := by
  let pg := machinePrograms images2752
  let adv' := underCap adv (Q - 2)
  let t₀ := compile pg adv' tp pk
  let tpr := priced j dec pg adv tp pk (Q - 2)
  let svc := c.service (config g) r T
  have hsafe : tpr.Safe L :=
    Uniform2754.Compiler.Tape.ReaderService.priced_safe j dec pg adv tp pk (Q - 2) perm
  have hend := ending_eq_replayCore c (config g) r T x tpr (Q - 2) L hsafe
  rw [hend]
  have hpr := priced_real_done pg pg_us dec sk h svc tp adv pk j Q kg floor6 low hdec win hB
  dsimp only at hpr
  have hrun_hist : (((svc.machine tpr).run x (Q - 2)).1.2) =
      (padEvents j (h j) 3115008 (fun m => evalWithAnswerFn h (pg_us .sign (sk, m)))
        (Raw.eval h pg sk t₀).2.2).reverse ++
        List.replicate 4 (Event.read j (h j)) := by
    rw [← ag (Q - 2) le_rfl]
    exact congrArg Prod.snd hpr
  have hcore_eq :
      replayCore (config g) r T (((svc.machine tpr).run x (Q - 2)).1.2) emptyCore =
      replayCore (config g) r T (Raw.eval h pg sk t₀).2.2.reverse emptyCore := by
    rw [hrun_hist, replayCore_append,
      replayCore_replicate_plain (config g) r T hj_fr (h j) 4 emptyCore]
    exact replayCore_padEvents_reverse (config g) r T hj_fr (h j) 3115008 _ _ emptyCore
  have win' : let res := execute h tp (count (after pg sk adv') 0) 0
              res.1 = true ∧ res.2 ≤ Q := by
    rw [under_exact pg h tp sk adv pk Q kg (by omega) low win]
    exact win
  have hce := compile_eq pg h tp sk adv' pk kg
  dsimp only at hce
  rw [hce] at win'
  obtain ⟨v, _, _, novel, ver, hiss, hans, hvread⟩ :=
    player_eval_win pg h tp sk adv' pk win'.1
  obtain ⟨d_dec, henc, hcand, hmsg_read⟩ :=
    verify2752_reads_msg h sk v.message pk v.signature ver
  let s_salt : Salt := ((d_dec.fields.salt.val : Nat) : Salt)
  obtain ⟨yA, hTy, hcov⟩ := hcov_kept v.message d_dec hcand
  rw [hend] at hcov
  have hread_run : ∃ w, Event.read (msg s_salt v.message) w ∈
      (((svc.machine tpr).run x (Q - 2)).1.2) := by
    refine ⟨h (msg s_salt v.message), ?_⟩
    rw [hrun_hist]
    apply List.mem_append_left
    rw [List.mem_reverse]
    exact mem_read_padEvents j (h j) 3115008 _ (hvread _ _ hmsg_read)
  refine issueLog_signal_of_history g r T (((svc.machine tpr).run x (Q - 2)).1.2)
    s_salt v.message yA hread_run hTy hcov ?_
  intro hsig
  rw [hcore_eq] at hsig
  obtain ⟨v_opt, hmem_rev, hch⟩ := replayCore_signed_empty (config g) r T _ hsig
  have hmem_ev : Event.issue v.message v_opt ∈ (Raw.eval h pg sk t₀).2.2 :=
    List.mem_reverse.mp hmem_rev
  have hmem_log := (hiss v.message v_opt).mp hmem_ev
  have hv_eq := hans v.message v_opt hmem_log
  rw [hv_eq] at hmem_log
  obtain ⟨b₀, hb₀, hbind_all⟩ := hbind_kept v.message s_salt hch hmem_log
  rw [hb₀] at hmem_log
  have hcont : (replay pg h tp sk (adv' pk) (calls h (pg .keygen sk)) 0).1.2.Contains
      v.message b₀ := ⟨⟨v.message, some b₀⟩, hmem_log, rfl, rfl⟩
  exact bytes_not_signed novel ver ⟨b₀, hcont, fun d' henc' hcand' => by
    have hd_eq : d' = d_dec := Decoded.injective (henc'.trans henc.symm)
    subst hd_eq
    exact hbind_all d' rfl hcand'⟩

end signal

#print axioms replayCore_later
#print axioms replayCore_signed_empty
#print axioms replayCore_seen_of_read
#print axioms ending_eq_replayCore
#print axioms paddedLen_le_calls
#print axioms pad_real_done
#print axioms priced_real_done
#print axioms player_eval_win
#print axioms verify2752_reads_msg
#print axioms issueLog_signal_of_history
#print axioms signal_of_kept_pad_2752
#print axioms signal_of_kept_priced_2752
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
