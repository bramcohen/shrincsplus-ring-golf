import Uniform2754IncompleteDegrees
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
open _root_.Uniform2754.IncompleteRows (Row Route chord wave rate projection)
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {B : ℕ} {k : Fin 3}

def suffixPrice (A : Row t) (n B r : ℕ) : ℚ≥0 :=
  let a := t+22-B
  chord A.roots r (fun e => if B = 28 then wave A.roots n a e r [32,28]
    else if B = 32 then wave A.roots n a e r [32]
    else _root_.Uniform2754.IncompleteRows.terminal A.roots A.rho n B a e r)

/-- All helper identities and the target law still occur in roleSum.
This is the remaining physical comparison at a fixed cut. -/
def RoleBound (A : Row t) (k : Fin 3) (n B : ℕ) :=
  ∀ u : Finset (Fin n), u.card ≠ 1 →
    roleSum A.roots k B (t+11) u ≤ (suffixPrice A n B u.card : ℚ)

def cutDot (A : Row t) (B : ℕ) (D : Fin n → Option Spot) : ℚ :=
  ∑ r ∈ range (n+1), (rate A.windows A.roots A.rho n t r (.cut B) : ℚ) *
    marksAt A.roots D r

theorem factorRate (A : Row t) (n B r : ℕ) :
    (rate A.windows A.roots A.rho n t r (.cut B) : ℚ) =
    Invoice.value (projection A.windows n B t) / 2^((B-(t+11+11))*(r-1)) *
      (suffixPrice A n B r : ℚ) := by
  change (((((projection A.windows n B t).1 : ℚ≥0) / 2^(projection A.windows n B t).2) /
    2^((B-(t+22))*(r-1)) * suffixPrice A n B r : ℚ≥0) : ℚ) = _
  unfold Invoice.value
  push_cast
  rfl

theorem dotFromRoles (A : Row t) (D : Fin n → Option Spot) (paid : RoleBound A k n B) :
    Invoice.value (projection A.windows n B t) *
      positiveFold k B (t+11) (fun _ => separated A.roots B (t+11) D) ≤ cutDot A B D := by
  have v := degreeBound A.roots k B (t+11) D (fun r => (suffixPrice A n B r : ℚ))
    (fun _ => by positivity) paid
  refine (mul_le_mul_of_nonneg_left v (by unfold Invoice.value; positivity)).trans ?_
  rw [mul_sum,cutDot]
  exact sum_le_sum fun r _ => by rw [factorRate]; exact le_of_eq (by ring)

theorem physicalDot (A : Row t) (D : Fin n → Option Spot) (paid : RoleBound A k n B)
    (route : Route.allowed t (.cut B)) (lo : 4 ≤ n) (hi : n ≤ 28)
    {Q : Ticket → Prop} {H : Family n}
    (vis : ∀ i, Exposed k (t+11) (H i))
    (time : ∀ i,t+11+stamp D i≤46) (hj : ∀ i, stamp D i≤9)
    (ex : Exposed k t Q) (target : loose (B/4) Q) (helpers : ∀ i, loose (B/4) (H i)) :
    probability (fun z : Bucket n × Ticket =>
      Event.regular k z.1 z.2 ∧ Q z.2 ∧ history (held k f (t+11) g H D) z.1) ≤
      probability Q * probability (history (held k f (t+11) g H D)) * cutDot A B D := by
  obtain ⟨cuts,cut,_,_⟩ := route
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cuts
  have z := positive (f:=f) (g:=g) A.windows D vis time hj cut ex (by omega)
    lo hi (by omega) (by omega) target helpers (fun _ => separated A.roots B (t+11) D)
    (fun _ _ e _ u _ => separatedNN _ _ _ _)
    (fun _ _ e _ u m => separatedBound _ _ _ cut u (by have := (mem_filter.mp m).2; omega))
  rw [mul_assoc] at z
  exact z.trans (mul_le_mul_of_nonneg_left (dotFromRoles A D paid) (mul_nonneg (probNN _) (probNN _)))

#print axioms physicalDot
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
