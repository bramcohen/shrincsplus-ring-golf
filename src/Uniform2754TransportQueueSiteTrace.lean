import Uniform2754TransportQueueSiteSearch
namespace Uniform2754.Menu.Transport.QueueSite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Search

structure Attempt where
  chains : Chains
  stop : State → Bool
  fuel : ℕ
def Attempt.final (t : Attempt) := t.chains.run t.stop t.fuel

structure Winner extends Attempt where
  clean : chains.Clean toAttempt.final
  selected : Half × Half
  win : Event.offer selected ∈ toAttempt.final.history

def Winner.accepted (t : Winner) := t.chains.accept t.toAttempt.final
  (t.chains.run_valid t.stop t.fuel) t.clean t.selected t.win
theorem Winner.valid (t : Winner) : t.toAttempt.final.Valid :=
  t.chains.run_valid t.stop t.fuel

end Search
open Search
namespace Layout
variable {K : Type} (w : Layout K)
def down : List (Fin 7) := (List.finRange 7).reverse

def expand (k : K) : Event → List (Read Half)
  | .extend b c i => w.read (.nonce k b c i) :: down.map (fun d => w.read (.q k b c d i))
  | .consume b p => w.read (.pair k b p) :: down.map (fun d => w.read (.h k b d p))
  | .offer p => [.owner (w.pos k) (w.owner k) p.1 p.2]

def issued (k : K) (s : State) := s.history.flatMap (w.expand k)
def ownerOf : Output K → K
  | .nonce k .. | .q k .. | .h k .. | .pair k .. => k

variable (t : K → Winner)
def accepted (k : K) := (t k).accepted
def batch (k : K) := w.issued k (t k).toAttempt.final

theorem covers_batch {o : Output K} (h : examined (accepted t) o) :
    w.read o ∈ w.batch t (ownerOf o) := by
  apply List.mem_flatMap.mpr
  cases o with
  | nonce k b c i =>
    exact ⟨.extend b c i, ((t k).valid.ext b c i).mpr h, List.mem_cons_self⟩
  | q k b c d i =>
    exact ⟨.extend b c i, ((t k).valid.ext b c i).mpr h,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,by simp [down],rfl⟩)⟩
  | pair k b p =>
    exact ⟨.consume b p, ((t k).valid.mid b p).mpr h,List.mem_cons_self⟩
  | h k b d p =>
    exact ⟨.consume b p, ((t k).valid.mid b p).mpr h,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,by simp [down],rfl⟩)⟩

theorem valid_batch {k : K} {r} (hr : r ∈ w.batch t k) :
    w.legitimate (accepted t) r := by
  obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp hr
  cases e with
  | extend b c i =>
    have hm := ((t k).valid.ext b c i).mp he
    rcases List.mem_cons.mp hr with rfl | hn
    · exact .inl ⟨.nonce k b c i,hm,rfl⟩
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hn
    exact .inl ⟨.q k b c d i,hm,rfl⟩
  | consume b p =>
    have hm := ((t k).valid.mid b p).mp he
    rcases List.mem_cons.mp hr with rfl | hn
    · exact .inl ⟨.pair k b p,hm,rfl⟩
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hn
    exact .inl ⟨.h k b d p,hm,rfl⟩
  | offer p =>
    have e : r = .owner (w.pos k) (w.owner k) p.1 p.2 := List.mem_singleton.mp hr
    subst r
    exact .inr (fun _ => by simp [ownerSlot])

/-- Stopped or failed owners are disjoint from the successful owner slots.
Their terminal event may include a duplicate or a partially read chain. -/
structure Stopped (w : Layout K) where
  pos : Position
  i : Fin 64
  other : ∀ k, (pos,i.val) ≠ (w.pos k,(w.owner k).val)
  attempt : Attempt
  count : ℕ

def Stopped.layout (f : Stopped w) : Layout Unit :=
  ⟨fun _ => f.pos,fun _ => f.i,fun _ _ _ _ => Subsingleton.elim _ _⟩

def Stopped.reads (f : Stopped w) :=
  ((f.layout w).issued () f.attempt.final).take f.count

theorem valid_stopped (f : Stopped w) {r} (hr : r ∈ f.reads w) :
    w.legitimate (accepted t) r := by
  right
  intro k bad
  have no (o : Output Unit) : r = (f.layout w).read o → False := by
    intro eq
    obtain ⟨i,hi⟩ := (f.layout w).belongs o
    exact f.other k (Option.some.inj (hi.symm.trans ((congrArg ownerSlot eq.symm).trans bad)))
  obtain ⟨e,_,hr'⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hr)
  cases e with
  | extend b c i =>
    rcases List.mem_cons.mp hr' with e | hn
    · exact no _ e
    obtain ⟨d,_,e⟩ := List.mem_map.mp hn
    exact no _ e.symm
  | consume b p =>
    rcases List.mem_cons.mp hr' with e | hn
    · exact no _ e
    obtain ⟨d,_,e⟩ := List.mem_map.mp hn
    exact no _ e.symm
  | offer p =>
    rw [List.mem_singleton.mp hr'] at bad
    contradiction


variable [Fintype K]
open Finset
def script (again : List K) (loss : List (Stopped w)) :=
  ((univ.toList ++ again).flatMap (w.batch t)) ++ loss.flatMap (fun f => f.reads w)

theorem valid_script (again loss) {r} (hr : r ∈ w.script t again loss) :
    w.legitimate (accepted t) r := by
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨k,_,hm⟩ := List.mem_flatMap.mp h
    exact w.valid_batch t hm
  · obtain ⟨f,_,hm⟩ := List.mem_flatMap.mp h
    exact w.valid_stopped t f hm

theorem covers_script (again loss) (o : Output K) (ho : examined (accepted t) o) :
    w.read o ∈ w.script t again loss := by
  exact List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨ownerOf o,List.mem_append_left _ (by simp),w.covers_batch t ho⟩)

structure Schedule (w : Layout K) (t : K → Winner) where
  again : List K
  loss : List (Stopped w)
  reads : List (Read Half)
  order : reads.Perm (w.script t again loss)

def straight (again : List K := []) (loss : List (Stopped w) := []) : Schedule w t :=
  ⟨again,loss,w.script t again loss,.refl _⟩

abbrev Tape := List (Read Half)
def playback : Control (Read Half) Tape where
  next := List.head?
  advance s _ _ _ := s.tail

theorem playback_eq (key : Read Half → ℕ) (v : Read Half → Option Label)
    (rs log : Tape) : asked playback key v rs.length rs log = rs := by
  induction rs generalizing log with
  | nil => rfl
  | cons i is ih =>
    simp only [List.length_cons,asked,playback,List.head?_cons,List.tail_cons]
    exact congrArg (List.cons i) (ih _)

namespace Schedule
variable {w t} (s : Schedule w t)
  (base : Base) (fallback : Field → Half → Label) (fixed : Read Half → Label)

def setup : Setup K Tape where
  base _ := base
  fallback := fallback
  fixed := fixed
  ctrl := playback
  start := s.reads
  fuel := s.reads.length
  accept _ := True

theorem eq (x) :
    w.requests (accepted t) (s.setup base fallback fixed) x = s.reads :=
  playback_eq _ _ s.reads []

theorem valid (x) (r) (hr : r ∈ w.requests (accepted t) (s.setup base fallback fixed) x) :
    w.legitimate (accepted t) r := by
  rw [s.eq] at hr
  exact w.valid_script t _ _ (s.order.mem_iff.mp hr)

theorem covers (x) (p) (hp : examined (accepted t) p) :
    w.read p ∈ w.requests (accepted t) (s.setup base fallback fixed) x := by
  rw [s.eq]
  exact s.order.mem_iff.mpr (w.covers_script t _ _ p hp)

variable [DecidableEq K]
def slice :=
  w.ownerSlice (accepted t) (s.setup base fallback fixed) (w.covered _ _
    (s.valid base fallback fixed _) (s.covers base fallback fixed _))

theorem law {x : K × Coord → Label}
    (hx : x ∈ box (w.build (accepted t) (s.setup base fallback fixed)).excluded) :
    let z := s.slice base fallback fixed
    Slice.prob (z.cells x) / Slice.prob ((box z.t.excluded).biUnion z.cells) =
      ∏ j, mass (x j) / norm (z.t.excluded j) := by
  exact w.requested_law (accepted t) (s.setup base fallback fixed) (fun _ _ => rfl)
    (s.valid base fallback fixed _) (s.covers base fallback fixed _) hx

#print axioms law
end Schedule
end Layout
end
end Uniform2754.Menu.Transport.QueueSite
-- probe orig032 1231
