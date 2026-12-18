import Uniform2754ChainRepairGapShortQuote
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired.Forest
variable {b : Fin 11} {c : ℕ} {i : Fin 63}

theorem routed (hj : 4*b.val+c<26)
    (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11)
    (hc : c<4) (lo : 29 ≤ n) (hi : n ≤ 73) {v : ℕ → ℕ} (cert : Plan.Projected n B v)
    (cut : 4*b.val+c+12 ≤ B)
    {u : ℚ} {m : ℕ} (route : Route n (4*b.val+c+1) m u)
    (start : 4*b.val+c+1 ≤ m) (stop : m ≤ B)
    {D : ℚ} (hd : 1 ≤ D) (Z : Scale) (zero : ∀ r,Z.V r 0=0)
    (V : (Fin n → Paired.Status) → ℕ → ℚ)
    (costs : ∀ (z : Core k) (s : Paired.Ranks (Fin n)) (A : Fin n → Finset (Core k)) (M : Fin n → ℚ)
      (g g₀ : Fin n → Paired.Status) (d : Fin n → ℤ) (inner : Fin n) (T : Finset (Fin n))
      (p : Packet k A (routeOf k z) (4*b.val+c) M g d inner),
      Change b.val c g₀ g T →
      ∃ (o R : ℚ) (W : ℕ → ℚ),0 ≤ o ∧ 0 ≤ R ∧
        (∀ h,partFee k g₀ b.val c T.card h ≤ R * o^h) ∧
        (∀ h ≤ n,h≠1 → ∃ (J : Finset Layout) (x : ℚ),
          let F := singleRoster p hj w hw (b.val+1) s
          (∀ a,key F a∈J) ∧ 0 ≤ x ∧ 0<x^h ∧ R*cost F J D o x (Grouped.read Z h)/x^h ≤ W h) ∧
        Grouped.linear (Coins.Integers.census v) (4*b.val+c+12) B m u n W ≤
          D^(need n (4*b.val+c+12) w.depth w.width)*V g₀ T.card) :
    Paid k n b c (lengthEvent (4*b.val+c) i) V := by
  intro z s A S M g g₀ d inner T p change inc
  obtain ⟨o,R,W,ho,hr,roll,layout,ceil⟩ := costs z s A M g g₀ d inner T p change
  exact boundedCell p hj w hw (b.val+1) s hc change lo hi cert cut (by omega) route
    start stop hd ho hr roll Z zero W layout ceil S inc
#print axioms routed
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

