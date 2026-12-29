import Uniform2752ReaderEmpty
import Uniform2752ReaderLinks
import Uniform2752ReaderFee

section
/-! Locate a first read from an annotated history. The suffix after
that entry is exactly the earlier history at the read, so a second
lookup there recovers a strictly earlier index. -/
namespace Uniform2754.Compiler.Tape.ReaderService.ReadLog
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable {sz : Sizes} {D : Type}
    (p : Service sz D) (t : Raw sz Bool) (x : D → Label)
    (o : Message → Lookup)

def logAt (i : ℕ) := ((p.machine t).run x i).1.2.map (annotate o)

def Fresh (i : ℕ) (q : Query) : Prop :=
  ∃ k es r, (p.machine t).run x i = ((.ask q k, es), r) ∧ cached q es = none

def response (i : ℕ) (q : Query) : BitVec 256 :=
  let z := (p.machine t).run x i
  p.answer z.1.2 q (PublicRun.visible x z.2)

def Missing (q : Query) (es : List (Entry sz)) : Prop :=
  ∀ v, Entry.read q v ∉ es

theorem cache (q : Query) (es : History sz) :
    Missing q (es.map (annotate o)) ↔ cached q es = none := by
  induction es with
  | nil => simp [Missing, cached]
  | cons e es ih =>
    cases e with
    | issue => simpa [Missing, annotate, cached] using ih
    | read r v =>
      by_cases h : r = q
      · subst r
        simp [Missing, annotate, cached]
        exact ⟨v, fun e => (e rfl).elim⟩
      · simpa [Missing, annotate, cached, h, Ne.symm h] using ih

theorem locate (q : Query) (w : BitVec 256) (tail : List (Entry sz))
    (fresh : Missing q tail) (n : ℕ) (pre : List (Entry sz))
    (eq : logAt p t x o n = pre ++ .read q w :: tail) :
    ∃ i < n, Fresh p t x i q ∧ logAt p t x o i = tail ∧ response p t x i q = w := by
  induction n generalizing pre with
  | zero =>
    change [] = _ at eq
    simp at eq
  | succ n ih =>
    have prev (pre' : List (Entry sz)) (e : logAt p t x o n = pre' ++ .read q w :: tail) :
        ∃ i < n+1, Fresh p t x i q ∧ logAt p t x o i = tail ∧ response p t x i q = w := by
      obtain ⟨i,hi,h⟩ := ih pre' e
      exact ⟨i, by omega, h⟩
    unfold logAt at eq
    rw [PublicRun.run] at eq
    generalize hz : (p.machine t).run x n = z at eq
    rcases z with ⟨⟨b,es⟩,r⟩
    cases b with
    | done => exact prev pre (by unfold logAt; rw [hz]; exact eq)
    | sign m k =>
      cases pre with
      | nil => simp [PublicRun.step, Service.machine, Service.next, annotate] at eq
      | cons a pre =>
        exact prev pre (by unfold logAt; rw [hz]; exact (List.cons.inj eq).2)
    | ask j k =>
      cases pre with
      | cons a pre =>
        exact prev pre (by unfold logAt; rw [hz]; exact (List.cons.inj eq).2)
      | nil =>
        have merge : (p.machine t).merge ((.ask j k,es),r) = r := by
          funext a
          simp [PublicRun.merge, Service.machine, Service.offer]
        rw [PublicRun.step, merge] at eq
        simp only [Service.machine, Service.next, List.map_cons,
          annotate, List.nil_append, List.cons.injEq, Entry.read.injEq] at eq
        obtain ⟨⟨eqj, hw⟩, eqtail⟩ := eq
        subst q tail
        have h := (cache o j es).mp fresh
        refine ⟨n, Nat.lt_succ_self _, ⟨k,es,r,hz,h⟩, ?_, ?_⟩
        · unfold logAt
          rw [hz]
        · unfold response
          rw [hz]
          rw [h] at hw
          exact hw

end
end Uniform2754.Compiler.Tape.ReaderService.ReadLog
end

section
/-! A history-only policy for the linked families. Read tests use the
first occurrence in chronological order, including a test of the
earlier prefix at a three-stage relay. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeterB.Seed ReadLog
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
attribute [local irreducible] frame

inductive Stage where
  | other
  | tipStart
  | keyStart
  | keyMiddle
  | tipEnd
  | keyEnd

structure Route (sz : Sizes) where
  stage : Query → Stage
  link : Query → BitVec 256 → Query
  tip : List (Entry sz) → Query → Option ℕ
  pk : ℕ
  ordinary : List (Entry sz) → Query → Action

namespace Route
variable {sz : Sizes} (s : Route sz)

def Plain (q : Query) : Prop := frame q = none ∧ q ≠ padding ∧ ¬ Form q

def Before (es : List (Entry sz)) (kind : Stage) (r : Query)
    (test : Query → List (Entry sz) → Prop) : Prop :=
  ∃ q w pre tail, Plain q ∧ s.stage q = kind ∧ s.link q w = r ∧
    es = pre ++ Entry.read q w :: tail ∧ Missing q tail ∧ test q tail

def prior (es : List (Entry sz)) (kind : Stage) (r : Query) :=
  s.Before es kind r (fun _ _ => True)

def triple (es : List (Entry sz)) (r : Query) :=
  s.Before es .keyMiddle r (fun q tail => s.prior tail .keyStart q)

def quote (es : List (Entry sz)) (q : Query) : Action :=
  match s.stage q with
  | .tipStart | .keyStart | .keyMiddle => .save
  | .tipEnd => if s.prior es .tipStart q then .doubleTip (s.tip es q) else .skip
  | .keyEnd => if s.triple es q then .key s.pk else .skip
  | .other =>
    let a := s.ordinary es q
    if a.bid.rate.k ≤ 1 then a else .skip

theorem saved (es : List (Entry sz)) (q : Query)
    (h : s.stage q = .tipStart ∨ s.stage q = .keyStart ∨ s.stage q = .keyMiddle) :
    (s.quote es q).bid.rate.k = 0 := by
  rcases h with h | h | h <;> rw [quote, h] <;> rfl

theorem costs (es : List (Entry sz)) (q : Query) :
    let k := (s.quote es q).bid.rate.k
    k ≤ 1 ∨ (k = 2 ∧ s.prior es .tipStart q) ∨ (k = 3 ∧ s.triple es q) := by
  dsimp only
  unfold quote
  cases h : s.stage q with
  | tipStart | keyStart | keyMiddle => exact Or.inl (Nat.zero_le _)
  | tipEnd =>
    by_cases a : s.prior es .tipStart q
    · exact Or.inr (Or.inl ⟨by rw [if_pos a]; rfl, a⟩)
    · left
      rw [if_neg a]
      exact le_rfl
  | keyEnd =>
    by_cases a : s.triple es q
    · exact Or.inr (Or.inr ⟨by rw [if_pos a]; rfl, a⟩)
    · left
      rw [if_neg a]
      exact le_rfl
  | other =>
    left
    dsimp only
    split
    · assumption
    · exact le_rfl

end Route
end
end Uniform2754.Compiler.Tape.ReaderService
end

section
/-! A successor query points to a unique first index on the short service. -/
namespace Uniform2754.Compiler.Tape.ReaderService.ReadLog
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable {sz : Sizes} {D : Type}
    (p : Service sz D) (t : Raw sz Bool) (x : D → Label)
    (o : Message → Lookup)

def stored (i : ℕ) (q : Query) := cached q ((p.machine t).run x i).1.2 ≠ none

theorem stored_next (i : ℕ) (q : Query) (h : stored p t x i q) :
    stored p t x (i+1) q := by
  unfold stored at *
  rw [PublicRun.run]
  generalize (p.machine t).run x i = z at h ⊢
  rcases z with ⟨⟨b,es⟩,r⟩
  cases b with
  | sign | done => exact h
  | ask j k =>
    simp only [PublicRun.step, Service.machine, Service.next, cached]
    split
    · simp
    · exact h

theorem stored_after {i j : ℕ} {q : Query} (h : Fresh p t x i q) (lt : i < j) :
    stored p t x j q := by
  change i+1 ≤ j at lt
  induction j, lt using Nat.le_induction with
  | base =>
    obtain ⟨k,es,r,eq,_⟩ := h
    unfold stored
    rw [PublicRun.run, eq]
    simp [PublicRun.step, Service.machine, Service.next, cached]
  | succ j _ ih => exact stored_next p t x j q ih

theorem fresh_unique {i j : ℕ} {q : Query} (h : Fresh p t x i q) (g : Fresh p t x j q) :
    i = j := by
  have miss {a : ℕ} (f : Fresh p t x a q) : ¬stored p t x a q := by
    obtain ⟨k,es,r,eq,hc⟩ := f
    simp [stored, eq, hc]
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (miss g (stored_after p t x h lt)).elim
  · exact eq
  · exact (miss h (stored_after p t x g gt)).elim

def firstIndex (q : Query) :=
  if h : ∃ i, Fresh p t x i q then h.choose else 0

theorem firstIndex_eq {i : ℕ} {q : Query} (h : Fresh p t x i q) :
    firstIndex p t x q = i := by
  have ex : ∃ j, Fresh p t x j q := ⟨i,h⟩
  rw [firstIndex, dif_pos ex]
  exact fresh_unique p t x ex.choose_spec h

def follow (link : Query → BitVec 256 → Query) (i : ℕ) :=
  match ((p.machine t).run x i).1.1 with
  | .ask q _ => firstIndex p t x (link q (response p t x i q))
  | _ => 0

theorem follow_eq (link : Query → BitVec 256 → Query)
    {i j : ℕ} {q r : Query} (hi : Fresh p t x i q) (hj : Fresh p t x j r)
    (e : link q (response p t x i q) = r) : follow p t x link i = j := by
  obtain ⟨k,es,v,eq,_⟩ := hi
  unfold follow
  rw [eq]
  exact (congrArg (firstIndex p t x) e).trans (firstIndex_eq p t x hj)

end
end Uniform2754.Compiler.Tape.ReaderService.ReadLog
end

section
/-! A saved read forces its next first occurrence. This suffices to
derive disjointness of the chosen predecessors even when many chains
can reach the same last address. Distance one is the nearest read. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure Forward (k : ℕ → ℕ) (n : ℕ) where
  next : ℕ → ℕ
  link : ∀ i, Fin (k i - 1) → ℕ
  earlier : ∀ i < n, ∀ t : Fin (k i - 1), link i t < i
  finish : ∀ i < n, ∀ t : Fin (k i - 1), next^[t.val+1] (link i t) = i
  saved : ∀ i < n, ∀ t : Fin (k i - 1), ∀ r ≤ t.val, k (next^[r] (link i t)) = 0

namespace Forward
variable {k : ℕ → ℕ} {n : ℕ} (f : Forward k n)

theorem prior (i : ℕ) (hi : i < n) (t : Fin (k i - 1)) :
    f.link i t < i ∧ k (f.link i t) = 0 :=
  ⟨f.earlier i hi t, f.saved i hi t 0 (Nat.zero_le _)⟩

private theorem distance (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n)
    (t : Fin (k i - 1)) (u : Fin (k j - 1)) (e : f.link i t = f.link j u) :
    u.val ≤ t.val := by
  by_contra! h
  have z := f.saved j hj u (t.val+1) h
  rw [← e, f.finish i hi t] at z
  omega

theorem unique (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n)
    (t : Fin (k i - 1)) (u : Fin (k j - 1)) (e : f.link i t = f.link j u) :
    i = j ∧ t.val = u.val := by
  have d := le_antisymm (f.distance j hj i hi u t e.symm) (f.distance i hi j hj t u e)
  have eq := f.finish i hi t
  rw [d, e, f.finish j hj u] at eq
  exact ⟨eq.symm, d⟩

include f in
theorem budget : ∀ r ≤ n, (∑ i ∈ Finset.range r, k i) ≤ r :=
  prefix_of_links k n f.link f.prior f.unique

/-- Ordered first occurrences for the two physical terminal families.
The same next-index function is used on both sides of every link. -/
def Ordered (k : ℕ → ℕ) (n : ℕ) (step : ℕ → ℕ) : Prop :=
  ∀ i < n, k i ≤ 1 ∨
    (k i = 2 ∧ ∃ j < i, k j = 0 ∧ step j = i) ∨
    (k i = 3 ∧ ∃ j < i, k j = 0 ∧ step j = i ∧ ∃ l < j, k l = 0 ∧ step l = j)

variable {step : ℕ → ℕ}

private theorem predecessor (h : Ordered k n step) (i : ℕ) (t : Fin (k i - 1)) :
    ∃ j, i < n → j < i ∧ step^[t.val+1] j = i ∧ ∀ r ≤ t.val, k (step^[r] j) = 0 := by
  by_cases hi : i < n
  · have near (j : ℕ) (lt : j < i) (z : k j = 0) (e : step j = i) (d : t.val = 0) :
        j < i ∧ step^[t.val+1] j = i ∧ ∀ r ≤ t.val, k (step^[r] j) = 0 := by
      rw [d]
      refine ⟨lt, e, fun r hr => ?_⟩
      rw [show r = 0 by omega]
      exact z
    have ht := t.isLt
    rcases h i hi with h1 | ⟨h2,j,lt,z,e⟩ | ⟨h3,j,lt,z,e,l,lt',z',e'⟩
    · omega
    · exact ⟨j, fun _ => near j lt z e (by omega)⟩
    · by_cases d : t.val = 0
      · exact ⟨j, fun _ => near j lt z e d⟩
      refine ⟨l, fun _ => ⟨lt'.trans lt, ?_, ?_⟩⟩
      · rw [show t.val = 1 by omega]
        exact (congrArg step e').trans e
      · intro r hr
        rcases show r = 0 ∨ r = 1 by omega with rfl | rfl
        · exact z'
        · exact (congrArg k e').trans z
  exact ⟨0, fun h' => (hi h').elim⟩

def ofOrdered (h : Ordered k n step) : Forward k n where
  next := step
  link i t := (predecessor h i t).choose
  earlier i hi t := ((predecessor h i t).choose_spec hi).1
  finish i hi t := ((predecessor h i t).choose_spec hi).2.1
  saved i hi t := ((predecessor h i t).choose_spec hi).2.2

end Forward
end
end Uniform2754.Compiler.Tape.ReaderService
end

section
/-! The saved indices for a double or triple are the first reads
found in the ordered prefix. The forward function uses the actual
response at the saved index. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Route
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open ReadLog
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {sz : Sizes} {D : Type} (s : Route sz)
    (p : Service sz D) (t : Raw sz Bool) (x : D → Label) (o : Message → Lookup)
    (k : ℕ → ℕ) (n : ℕ)

def Follows : Prop :=
  (∀ i < n, ∀ q, Fresh p t x i q → Plain q →
    k i = (s.quote (logAt p t x o i) q).bid.rate.k) ∧
  (∀ i < n, k i ≤ 1 ∨ ∃ q, Fresh p t x i q ∧ Plain q)

theorem earlier (ok : s.Follows p t x o k n) {i : ℕ} (hi : i < n)
    {r : Query} (hr : Fresh p t x i r)
    {kind : Stage} (kind_ok : kind = .tipStart ∨ kind = .keyStart ∨ kind = .keyMiddle)
    {test : Query → List (Entry sz) → Prop}
    (h : s.Before (logAt p t x o i) kind r test) :
    ∃ j < i, k j = 0 ∧ ReadLog.follow p t x s.link j = i ∧
      ∃ q, Fresh p t x j q ∧ test q (logAt p t x o j) := by
  obtain ⟨q,w,pre,tail,hq,stage,link,eq,miss,good⟩ := h
  obtain ⟨j,lt,fresh,atj,answer⟩ := locate p t x o q w tail miss i pre eq
  refine ⟨j,lt,?_,follow_eq p t x s.link fresh hr (by rw [answer, link]),q,fresh,?_⟩
  · rw [ok.1 j (lt.trans hi) q fresh hq]
    exact s.saved _ q (by rw [stage]; exact kind_ok)
  · rw [atj]
    exact good

theorem ordered (ok : s.Follows p t x o k n) :
    Forward.Ordered k n (ReadLog.follow p t x s.link) := by
  intro i hi
  rcases ok.2 i hi with small | ⟨r, hr, plain⟩
  · exact Or.inl small
  have prices := s.costs (logAt p t x o i) r
  dsimp only at prices
  rw [← ok.1 i hi r hr plain] at prices
  rcases prices with small | ⟨two,h⟩ | ⟨three,h⟩
  · exact Or.inl small
  · unfold prior at h
    obtain ⟨j,lt,z,e,_⟩ := s.earlier p t x o k n ok hi hr (Or.inl rfl) h
    exact Or.inr (Or.inl ⟨two,j,lt,z,e⟩)
  · unfold triple at h
    obtain ⟨j,lt,z,e,q,fresh,pre⟩ :=
      s.earlier p t x o k n ok hi hr (Or.inr (Or.inr rfl)) h
    unfold prior at pre
    obtain ⟨l,lt',z',e',_⟩ :=
      s.earlier p t x o k n ok (lt.trans hi) fresh (Or.inr (Or.inl rfl)) pre
    exact Or.inr (Or.inr ⟨three,j,lt,z,e,l,lt',z',e'⟩)

end
end Uniform2754.Compiler.Tape.ReaderService.Route
end

section
/-! The route classifier sees the annotated suffix of this very run.
Every costly proposed tick comes from a plain first read. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Route
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeterB.Seed ReadLog Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
attribute [local irreducible] frame
variable {sz : Sizes} (s : Route sz) (d : Desk sz) (o : Message → Lookup) (b : BitVec 256)

def tickWith (f : Bid → ℕ) (w : RunState sz (Empty × Coord)) :=
  f (proposed padding (seedBid (d.withActions s.quote).quote)
    (observe (session o b w.1, w.2)))

private theorem ask_view (q : Query) (k : BitVec 256 → Raw sz Bool)
    (es : History sz) (r : Empty × Coord → Bool) :
    observe (session o b (Raw.ask q k,es),r) =
      some ((Raw.ask q (fun w => encodedTree (k w)), history o b es),r) := rfl

variable (f : Bid → ℕ)

private theorem fresh_tick (q : Query) (k : BitVec 256 → Raw sz Bool)
    (es : History sz) (r : Empty × Coord → Bool)
    (plain : Plain q) (fresh : cached q es = none) :
    s.tickWith d o b f ((.ask q k,es),r) =
      f (s.quote (es.map (annotate o)) q).bid := by
  unfold tickWith
  dsimp only
  rw [ask_view, d.read_action s.quote o b es r q plain.2.2 plain.2.1 plain.1 fresh]

private theorem expensive (zero : f (silentBid 0) ≤ 1) (six : f (silentBid 6) ≤ 1)
    (stop : f (silentBid 11) ≤ 1) (w : RunState sz (Empty × Coord)) (h : ¬ s.tickWith d o b f w ≤ 1) :
    ∃ q k es r, w = ((Raw.ask q k,es),r) ∧ cached q es = none ∧ Plain q := by
  rcases w with ⟨⟨t,es⟩,r⟩
  cases t with
  | done => exact (h stop).elim
  | sign => exact (h zero).elim
  | ask q k =>
    unfold tickWith at h
    dsimp only at h
    rw [ask_view, proposed] at h
    cases hf : frame q with
    | some l => simp only [hf, Option.isSome_some, if_true] at h; exact (h zero).elim
    | none =>
      simp only [hf, Option.isSome_none, Bool.false_eq_true, if_false] at h
      by_cases pad : q = padding
      · rw [if_pos pad] at h
        exact (h six).elim
      rw [if_neg pad, cache_short o b es pad] at h
      cases hc : cached q es with
      | some z => simp only [hc, Option.isSome_some, if_true] at h; exact (h zero).elim
      | none =>
        refine ⟨q,k,es,r,rfl,hc,hf,pad,?_⟩
        intro form
        simp only [hc, Option.isSome_none, Bool.false_eq_true, if_false, seedBid, if_pos form] at h
        exact (h six).elim

def ticks (b : Bid) := b.rate.k

abbrev tick := s.tickWith d o b ticks

variable (p : Service sz (Empty × Coord)) (t : Raw sz Bool)
    (x : Empty × Coord → Label) (n : ℕ)

theorem follows (k : ℕ → ℕ)
    (eq : ∀ i < n, k i = s.tick d o b ((p.machine t).run x i)) :
    s.Follows p t x o k n := by
  constructor
  · rintro i hi q ⟨a,es,r,h,fresh⟩ plain
    rw [eq i hi, ReadLog.logAt, h]
    exact s.fresh_tick d o b ticks q a es r plain fresh
  · intro i hi
    by_cases small : k i ≤ 1
    · exact Or.inl small
    rw [eq i hi] at small
    obtain ⟨q,a,es,r,h,fresh,plain⟩ := s.expensive d o b ticks le_rfl le_rfl (Nat.zero_le _) _ small
    exact Or.inr ⟨q,⟨a,es,r,h,fresh⟩,plain⟩

end
end Uniform2754.Compiler.Tape.ReaderService.Route
end
