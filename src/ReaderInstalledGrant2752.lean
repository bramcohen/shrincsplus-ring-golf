import Uniform2752NonceNoIssue
import Uniform2752NonceFirstRead
import ReaderGrantClosure2752

/-! Strict grants at the two row-two children. ReaderInstalledProducer2752 §1. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial)
open Channel Channel.Live
open Physical (Locator releasedAt isQuarter packed position_inj)
open Uniform2754.Calls.Wire (Position Ring widen)
open _root_.Alias29.U2752
open _root_.Alias29.U2754.DigestP (Point)
open _root_.Alias29.Digest (Ticket)
open Short2755.Primary.RootGame.Alias29 (Site)
open Short2755.Primary.RootGame.Alias29.Event (Grant)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def childZero (x : Position) (i : Fin 256) (b : Bool) : Loc :=
  (x, ⟨2, by decide⟩, Bottom.child ⟨i.val, by omega⟩ b, 0)

def locator : Locator := fun x i => (childZero x i false, childZero x i true)

def tickets (pt : Point) (h : Hash) (es : History CappedWriter.size) (p : P) :
    Set Ticket :=
  {b | ∃ m sig, Event.issue m (some sig) ∈ es ∧
    Short2755.Primary.RootGame.Alias29.Draw2754P.read pt
      (h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig))).toFin = (p,b)}

def available (pt : Point) (h : Hash) (k : P → Fin 3) (A : ℕ → ℕ)
    (es : History CappedWriter.size) (l : Loc) : Bool :=
  decide (∃ p, l.1 = widen (packed p) ∧ ∃ n,
    Grant (k p) (fun t : ↥(tickets pt h es p) => t.val) A n
      l.2.1.val l.2.2.1 l.2.2.2.val)

/-- The grant rule consults the hash table only at salt queries of recorded issues. -/
theorem available_congr_of_issued_salts (pt : Point) {h h' : Hash} (k : P → Fin 3) (A : ℕ → ℕ)
    (es : History CappedWriter.size)
    (agree : ∀ m sig, Event.issue m (some sig) ∈ es →
      h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig)) =
        h' (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig))) :
    available pt h k A es = available pt h' k A es := by
  have same : tickets pt h es = tickets pt h' es := by
    funext p
    ext b
    change (∃ m sig, Event.issue m (some sig) ∈ es ∧
      Short2755.Primary.RootGame.Alias29.Draw2754P.read pt
        (h (Issued.SplitSalt.ask m (Signer.IssueWire.wire.salt sig))).toFin = (p,b)) ↔ _
    constructor
    · rintro ⟨m, sig, event, read⟩
      exact ⟨m, sig, event, by rw [← agree m sig event]; exact read⟩
    · rintro ⟨m, sig, event, read⟩
      exact ⟨m, sig, event, by rw [agree m sig event]; exact read⟩
  unfold available
  rw [same]

theorem available_mono (pt : Point) (h : Hash) (k : P → Fin 3) (A : ℕ → ℕ)
    {es later : History CappedWriter.size} (sub : ∀ ev ∈ es, ev ∈ later) (l : Loc)
    (released : available pt h k A es l = true) : available pt h k A later l = true := by
  unfold available at released ⊢
  obtain ⟨p, pos, n, grant⟩ := of_decide_eq_true released
  apply decide_eq_true
  refine ⟨p, pos, n, Grant.mono ?_ grant⟩
  intro t
  obtain ⟨m, sig, event, read⟩ := t.property
  exact ⟨⟨t.val, m, sig, sub _ event, read⟩, rfl⟩

theorem available_of_unary_input (pt : Point) (h : Hash) (k : P → Fin 3) (A : ℕ → ℕ)
    (es : History CappedWriter.size) (l : Loc) (bound : l.2.2.2.val + 1 < 36)
    (input : available pt h k A es (l.1, l.2.1, l.2.2.1, ⟨l.2.2.2.val + 1, bound⟩) = true) :
    available pt h k A es l = true := by
  unfold available at input ⊢
  obtain ⟨p, pos, n, grant⟩ := of_decide_eq_true input
  apply decide_eq_true
  refine ⟨p, pos, n + 1, ?_⟩
  rw [Grant]
  exact .inr (.inr (.inr (.inl grant)))

theorem available_of_pair_inputs (pt : Point) (h : Hash) (k : P → Fin 3) (A : ℕ → ℕ)
    (es : History CappedWriter.size) (l : Loc) (row : l.2.1.val < 45) (cap : l.2.2.2.val = A l.2.1.val)
    (left : available pt h k A es
      (l.1, ⟨l.2.1.val + 1, by have := l.2.1.property; omega⟩, Bottom.child l.2.2.1 false, 0) = true)
    (right : available pt h k A es
      (l.1, ⟨l.2.1.val + 1, by have := l.2.1.property; omega⟩, Bottom.child l.2.2.1 true, 0) = true) :
    available pt h k A es l = true := by
  unfold available at left right ⊢
  obtain ⟨p, lpos, nₗ, lgrant⟩ := of_decide_eq_true left
  obtain ⟨q, rpos, nᵣ, rgrant⟩ := of_decide_eq_true right
  have same : p = q := position_inj (lpos.symm.trans rpos)
  subst q
  apply decide_eq_true
  refine ⟨p, lpos, max nₗ nᵣ + 1, ?_⟩
  rw [Grant]
  exact .inr (.inr (.inr (.inr ⟨row, cap, lgrant.later (le_max_left _ _), rgrant.later (le_max_right _ _)⟩)))

/-- A nonseed deep call with all its inputs released has its output in the same closure. -/
theorem available_of_deep_no_miss {K : Type} (Δ : Deep CappedWriter.size K)
    (pt : Point) (h : Hash) (k : P → Fin 3) (A : ℕ → ℕ)
    (avail : Δ.avail = available pt h k A) (cap : ∀ j : Bottom.Row, A j.val = (Bottom.cap j).val)
    (es : History CappedWriter.size) (c : DCell)
    (seed : kind Δ c.1 ≠ .seed) (out : kind Δ c.1 ≠ .out) (ready : miss Δ es c = none) :
    available pt h k A es c.1 = true := by
  let l := c.1
  change kind Δ l ≠ .seed at seed
  change kind Δ l ≠ .out at out
  have site : Δ.siteOK l.2.1 l.2.2.1 := by
    by_contra no
    exact out (by simp [kind, no])
  have nonseed : ¬ (l.2.1.val = 45 ∧ l.2.2.2.val = 35) := by
    intro atSeed
    exact seed (by simp [kind, site, atSeed])
  by_cases below : l.2.2.2.val < (Bottom.cap l.2.1).val
  · have bound : l.2.2.2.val + 1 < 36 := by
      have := (Bottom.cap l.2.1).isLt
      omega
    let input : Loc := (l.1, l.2.1, l.2.2.1, ⟨l.2.2.2.val + 1, bound⟩)
    have shape : kind Δ l = .unary input := by simp [kind, site, nonseed, below, input]
    have ready' : miss Δ es c = none := ready
    rw [miss, show kind Δ c.1 = .unary input from shape, avail] at ready'
    have released : available pt h k A es input = true := by
      by_contra hidden
      rw [if_neg hidden] at ready'
      cases ready'
    exact available_of_unary_input pt h k A es l bound released
  · have pair : l.2.2.2 = Bottom.cap l.2.1 ∧ l.2.1.val < 45 := by
      by_contra no
      exact out (by simp [kind, site, nonseed, below, no])
    have nextRow : 2 ≤ l.2.1.val + 1 ∧ l.2.1.val + 1 ≤ 45 := by
      have bounds := l.2.1.property
      have row := pair.2
      omega
    let left : Loc := (l.1, ⟨l.2.1.val + 1, nextRow⟩, Bottom.child l.2.2.1 false, 0)
    let right : Loc := (l.1, ⟨l.2.1.val + 1, nextRow⟩, Bottom.child l.2.2.1 true, 0)
    have shape : kind Δ l = .pair left right := by simp [kind, site, nonseed, below, pair, left, right]
    have ready' : miss Δ es c = none := ready
    rw [miss, show kind Δ c.1 = .pair left right from shape, avail] at ready'
    have lvis : available pt h k A es left = true := by
      by_contra hidden
      rw [if_pos hidden] at ready'
      cases ready'
    rw [if_neg (fun hidden => hidden lvis)] at ready'
    have rvis : available pt h k A es right = true := by
      by_contra hidden
      rw [if_pos hidden] at ready'
      cases ready'
    exact available_of_pair_inputs pt h k A es l pair.2
      ((congrArg Fin.val pair.1).trans (cap l.2.1).symm) lvis rvis

/-- The deep rule cannot reveal the word of a location still outside the release closure. -/
theorem deepRule_none_of_hidden_output {K : Type} (Δ : Deep CappedWriter.size K)
    (pt : Point) (h : Hash) (k : P → Fin 3) (A : ℕ → ℕ)
    (avail : Δ.avail = available pt h k A) (cap : ∀ j : Bottom.Row, A j.val = (Bottom.cap j).val)
    (es : History CappedWriter.size) (c : DCell) (out : kind Δ c.1 ≠ .out)
    (hidden : available pt h k A es c.1 = false) : deepRule Δ es c = none := by
  unfold deepRule
  apply if_pos
  by_cases seed : kind Δ c.1 = .seed
  · exact .inl seed
  · refine .inr (.inl fun ready => ?_)
    have released := available_of_deep_no_miss Δ pt h k A avail cap es c seed out ready
    rw [hidden] at released
    contradiction

/-- If the input is still hidden at a test, it was hidden on every earlier prefix of that walk. -/
theorem hidden_on_prefix (pt : Point) (h : Hash) (k : P → Fin 3) (A : ℕ → ℕ)
    {K : Type} (p : Service CappedWriter.size (K × Coord)) (t : Raw CappedWriter.size Bool)
    (x : K × Coord → Uniform2754.Menu.Label) {i j : ℕ} (le : i ≤ j) (l : Loc)
    (hidden : available pt h k A (Run p t x j).1.2 l = false) :
    available pt h k A (Run p t x i).1.2 l = false := by
  obtain ⟨added, history⟩ := hist_suffix p t x i (j - i)
  rw [show i + (j - i) = j by omega] at history
  apply Bool.eq_false_iff.mpr
  intro released
  have visible := available_mono pt h k A (es := (Run p t x i).1.2)
    (later := (Run p t x j).1.2) (fun ev mem => by rw [history]; exact List.mem_append_right _ mem)
    l released
  rw [hidden] at visible
  contradiction

theorem grantTicket {H : Type} {k : Fin 3} {a : H → Ticket}
    {A : ℕ → ℕ} {n j e : ℕ} {i : Site}
    (g : Grant k a A n j i e) : Nonempty H := by
  induction n generalizing j i e with
  | zero => exact False.elim g
  | succ n ih =>
    rw [Grant] at g
    rcases g with old | ⟨t,_⟩ | ⟨t,_⟩ | up | ⟨_,_,left,_⟩
    · exact ih old
    · exact ⟨t⟩
    · exact ⟨t⟩
    · exact ih up
    · exact ih left

variable {K V : Type}

theorem unavailable (w : Trial K) {p : P} {j i : ℕ}
    (first : w.First j p) (le : i ≤ j)
    (k : P → Fin 3) (A : ℕ → ℕ) (l : Loc)
    (pos : l.1 = widen (packed p)) :
    available w.P w.h k A (Run w.p w.tree w.x i).1.2 l ≠ true := by
  intro h
  unfold available at h
  obtain ⟨q,hq,n,g⟩ := of_decide_eq_true h
  have same : q = p := position_inj (hq.symm.trans pos)
  subst q
  obtain ⟨t⟩ := grantTicket g
  obtain ⟨m,sig,event,eq⟩ := t.property
  obtain ⟨s,hs,_,off⟩ := noPriorIssue w first le event
  have idSig : sig = s := Option.some.inj hs
  subst s
  exact off (congrArg Prod.fst eq)

theorem hidden (w : Trial K) (G : ReaderGateP CappedWriter.size K V)
    (d : Tp w.N) (service : w.p = (schema G.Δ).service d)
    (k : P → Fin 3) (A : ℕ → ℕ)
    (rel : G.zavail = available w.P w.h k A)
    (layout : ∀ r : Ring, isQuarter r → G.Q.zeros r = locator r.p r.site)
    {p : P} {j i : ℕ} (first : w.First j p) (le : i ≤ j) (z : Zeros p) :
    ¬ releasedAt G w.x w.tree d p z i := by
  rintro ⟨u,hu⟩
  rw [← service, rel, layout _ (valid_packet p z u)] at hu
  exact unavailable w first le k A _ rfl hu

#print axioms locator
#print axioms available
#print axioms available_congr_of_issued_salts
#print axioms available_mono
#print axioms available_of_unary_input
#print axioms available_of_pair_inputs
#print axioms available_of_deep_no_miss
#print axioms deepRule_none_of_hidden_output
#print axioms hidden_on_prefix
#print axioms grantTicket
#print axioms unavailable
#print axioms hidden
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
