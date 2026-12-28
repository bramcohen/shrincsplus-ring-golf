import Uniform2752JoinRoot
import Uniform2752JoinStore

/-! Pointwise exhaustion on the scan's normalized recovery stores.
The lower trees count callbacks with credit left. The top tree falls
back only after testing every recovery pair. -/

namespace Uniform2752.JoinRun
open Uniform2752.JoinPackets Uniform2752.JoinProducer Uniform2752.JoinReplay
open Uniform2752.JoinClean Uniform2752.JoinStore Uniform2752.Trees
open Uniform2752.JoinHeap Uniform2752.JoinAll
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

local instance bodyEq : DecidableEq Body := Classical.typeDecidableEq _

def out (p : Runs Body) := refs p.first p.batch

def readAt (p : Runs Body) (d : Body → Value) := load d p.first p.batch

/-- The lazy pass may suspend at any actual half-step. HT3 uses no skip. -/
inductive Exhausted (cap : ℕ) (ok : JoinReuse.Pair → Bool) (L R : List ℕ) : Prop
  | lower (s : ℕ) (short : (JoinOffers.offers ok s L R).length < cap)
  | top (one : cap = 1) (empty : JoinReuse.rows ok L R = [])

theorem shortage {p q : Runs Body} {l r : Body → Value} {m cap : ℕ}
    (hl : Safe l p.first p.batch) (hr : Safe r q.first q.batch)
    (h : Exhausted cap (JoinRoot.test (readAt p l) (readAt q r) (agree m)) (out p) (out q)) :
    ((combine m (p.map l) (q.map r)).keep cap).batch.length < cap := by
  have e : (out p).map (readAt p l) = p.batch.map l := contents _ _ _
  have d : (out q).map (readAt q r) = q.batch.map r := contents _ _ _
  simp only [combine,Runs.keep,Runs.map,List.length_take]
  rw [← e,← d]
  apply lt_of_le_of_lt (Nat.min_le_right _ _)
  cases h with
  | lower s short =>
    exact JoinRoot.lower _ _ _ _ _ pack s _
      (vector _ _ (List.Nodup.of_map l hl.batch))
      (vector _ _ (List.Nodup.of_map r hr.batch)) short
  | top one empty =>
    subst cap
    exact JoinRoot.top _ _ _ _ _ pack empty

variable (T : Tree) (f : Tree.Prepare) (g : G)

def stopped (j : ℕ) : Shape → Prop
  | .leaf _ => False
  | .join m _ cap a b =>
    let p := (scan T f).run g (2*j) a
    let q := (scan T f).run g (2*j+1) b
    let l := readAt p ((scan T f).read g (2*j))
    let r := readAt q ((scan T f).read g (2*j+1))
    Exhausted cap (JoinRoot.test l r (agree m)) (out p) (out q)

/-- At j = 1 and s = ht i, the conclusion is the lower cover's failure event. -/
theorem failure (j : ℕ) (s : Shape) (h : stopped T f g j s) :
    ¬ NoTwins T f g j s ∨ ((scan T f).run g j s).batch.length < s.out := by
  by_cases clean : NoTwins T f g j s
  · right
    cases s with
    | leaf n => exact False.elim h
    | join m n cap a b =>
      rw [NoTwins] at clean
      rw [Rules.run]
      exact shortage (m := m) (cap := cap)
        (of_scan clean.1.1 clean.1.2) (of_scan clean.2.1.1 clean.2.1.2) h
  · exact Or.inl clean

/-- All lazy prefixes and all states of the recovery loop at a producer. -/
def distinctAt (j : ℕ) (s : Shape) : Prop :=
  let p := (scan T f).run g j s
  let l := (scan T f).read g j
  (∀ U, U <+: p.first → (U.map l).Nodup) ∧
    ∀ U, U <+: p.batch → ((cells p.first U).map l).Nodup ∧ (refs p.first U).Nodup

theorem distinct_of_scan {j : ℕ} {s : Shape} (c : Clear T f g j s)
    (u : Unique T f g j s) : distinctAt T f g j s := by
  have h := of_scan c u
  exact ⟨fun _ pre => h.first.sublist (pre.sublist.map _),fun _ pre => h.prefix pre⟩

def distinctBelow (j : ℕ) : Shape → Prop
  | .leaf _ => True
  | .join _ _ _ a b =>
    distinctAt T f g (2*j) a ∧ distinctAt T f g (2*j+1) b ∧
    distinctBelow (2*j) a ∧ distinctBelow (2*j+1) b

theorem allocated (j : ℕ) (s : Shape) (h : NoTwins T f g j s) :
    distinctBelow T f g j s := by
  induction s generalizing j with
  | leaf => trivial
  | join m n cap a b l r =>
    rw [NoTwins] at h
    exact ⟨distinct_of_scan T f g h.1.1 h.1.2,
      distinct_of_scan T f g h.2.1.1 h.2.1.2,l _ h.2.2.1,r _ h.2.2.2⟩

theorem cover_event (j : ℕ) (s : Shape)
    (h : ¬ distinctBelow T f g j s ∨ stopped T f g j s) :
    ¬ NoTwins T f g j s ∨ ((scan T f).run g j s).batch.length < s.out := by
  rcases h with twin | stop
  · exact Or.inl (mt (allocated T f g j s) twin)
  · exact failure T f g j s stop

#print axioms allocated
#print axioms cover_event
#print axioms shortage
#print axioms failure
end
end Uniform2752.JoinRun
