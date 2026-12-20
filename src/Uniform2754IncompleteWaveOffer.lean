import Uniform2754IncompleteWaveCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteRows (Row Route projection)
variable {B : ℕ} {k : Fin 3} {s L : Finset (Fin n)}

/-- The fractional weight is applied before fixing the set of owners.
The ranks of unused labels need no restriction. -/
structure Offer (n : ℕ) where
  e : Shape n
  test : DrawRanks n → Prop
  weight : ℚ≥0

namespace Offer
variable (o : Offer n)

structure Valid (B : ℕ) (s L : Finset (Fin n)) : Prop where
  late : Late o.e L
  future : futureOnly (B/4) o.test
  target : B+o.e.1.length ≤ 46
  ends : ∀ i ∈ s, B+(o.e.2 i).lag+(o.e.2 i).bits.length ≤ 46

def fits (k : Fin 3) (B : ℕ) (s : Finset (Fin n)) (z : Bucket n × Ticket) :=
  turns z.2 B o.e.1 ∧
    (∀ i ∈ s, visit k B ⟨(Event.path k z.2).site B,false⟩ (o.e.2 i) (z.1 i)) ∧
    o.test (ranksOf (z.2,z.1))

def event (k : Fin 3) (t B : ℕ) (s : Finset (Fin n)) (Q : Ticket → Prop) (H : Family n)
    (z : Bucket n × Ticket) :=
  ((passed k z.1 Q t B z.2 ∧ turns z.2 B o.e.1) ∧
    joint k B false H s o.e.2 ((Event.path k z.2).site B) z.1) ∧
    o.test (ranksOf (z.2,z.1))

def raw (A : Row t) (B : ℕ) (s : Finset (Fin n)) (D : Fin n → Option Spot) :=
  (1 / 2^o.e.1.length : ℚ) * (∏ i ∈ s, fee (t+11) (B+(o.e.2 i).lag) (o.e.2 i).bits) *
    (1 + ∑ u ∈ pairs s, separated A.roots B (t+11) D o.e u) *
    probability o.test * (o.weight : ℚ)

theorem bound (A : Row t) (D : Fin n → Option Spot) (ok : o.Valid B s L)
    (ne : s.Nonempty) (route : Route.allowed t (.cut B)) (lo : 4 ≤ n) (hi : n ≤ 28)
    {Q : Ticket → Prop} {H : Family n}
    (vis : ∀ i, Exposed k (t+11) (H i))
    (time : ∀ i,t+11+stamp D i≤46) (hj : ∀ i, stamp D i≤9)
    (ex : Exposed k t Q) (target : loose (B/4) Q) (helpers : ∀ i, loose (B/4) (H i)) :
    (o.weight : ℚ) * probability (o.event k t B s Q (held k f (t+11) g H D)) ≤
      probability Q * probability (history (held k f (t+11) g H D)) *
        Invoice.value (projection A.windows n B t) * o.raw A B s D := by
  obtain ⟨cuts,cut,_,_⟩ := route
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cuts
  have z := projectedMarked (f:=f) (g:=g) A.windows false o.e.2 ne D vis time
    (fun i _ => hj i) cut ok.ends ex (by omega) lo hi (by omega) o.e.1 ok.target
    (separated A.roots B (t+11) D o.e)
    (fun _ _ => separatedNN _ _ _ _)
    (fun u m => separatedBound _ _ _ cut u (by have := (mem_filter.mp m).2; omega))
  have h := splitAssignment (t:=t) (k:=k) false s o.e.2 o.e.1
    (by omega : B = 4*(B/4)) target (freeHeld (k:=k) (f:=f) (t:=t+11) (g:=g) D helpers) ok.future
  refine (mul_le_mul_of_nonneg_left (h.le.trans
    (mul_le_mul_of_nonneg_right z (probNN _))) (by positivity : 0 ≤ (o.weight : ℚ))).trans ?_
  unfold raw
  exact le_of_eq (by ring)

#print axioms bound
end Offer
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
