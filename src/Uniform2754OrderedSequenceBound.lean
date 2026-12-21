import Uniform2754OrderedTermsCombined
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {M : Policies}
    {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Reentry.Uniform2754.HighSource
variable {p : Fin 44} {x : Ticket} {d : ℕ} {H : Ticket → Prop}



open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional
open Continuing (tickets)





namespace Terms
variable {h : ℕ} (L : Terms n) {U : Fin n → Finset (Core k)}



theorem sequenceBound (e : Option (Fin n) ≃ Fin (n+1)) (a : Fin n)
    (X : ℕ → Ticket) (V : ℕ → Fin n → Finset (Core k))
    (stop : ∀ d ≤ g,pattern p.val d (len g d) (X d))
    (one : ∀ d ≤ g,(Fintype.piFinset (tickets (V d))).Nonempty)
    (lo : 26 ≤ p.val) (hi : 4*B≤32) (short : lag≤3) (small : g≤8)
    (time : 4*B=p.val+1+lag)
    (closed : ∀ d ≤ g,Closed (routeOf k) (V d a) (p.val+1+g))
    (edge : ∀ d ≤ g,∀ y∈V d a,markAt (routeOf k y) (Event.path k (X d)) p.val g (size g))
    (helpers : ∀ d ≤ g,∀ G b,L.readyExcept (Event.path k (X d)) (4*B) G b (V d) a)
    {cost : ℚ} (fit : L.Fits e a p.val (4*B) g lag cost) :
    stoppedBill (fun d => _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional.alternate p B (V d) a g d (X d)) g ≤ cost := by
  obtain ⟨early,tail,pre,activeFee,last,limit⟩ := fit
  have free (d) (hd : d ≤ g) := visibleCore (closed d hd) le_rfl (by omega)
  refine le_trans (stoppedQuote (lag:=lag) _ _ _ ?_ ?_ ?_) limit
  · intro d hd
    have lt : d < g := by omega
    exact L.prior (one d lt.le) a (stop d lt.le) (by omega) lt lo (by omega)
      (by omega) small (closed d lt.le) (edge d lt.le) (helpers d lt.le 0 0) (pre (by omega))
  · intro le
    have pay := activeFee le
    unfold priced at pay
    refine pay.departures (e none) (G:=g-lag) (by omega) ?_ ?_ _ ?_
    · simp [active,extended]
    · simp [active,extended]
    intro b hb
    have bound : lag+b ≤ g := by omega
    let D := L.retired a p.val (4*B) (g+1)
    obtain ⟨S,cert⟩ := alternatePrice e _ (one _ bound) a (free _ bound) (stop _ bound)
      (by omega) bound lo (by omega) short small time
      (fun j => j.elim (fun v => v=true) D.accept) (fun j => j.elim (fun _ => 1) D.charge)
      rfl (by simp [D,retired]) (by simp [D,retired,markedFees]) (closed _ bound) (edge _ bound)
      (L.markedReady (helpers _ bound _ _) p.val (g+1))
    rw [Nat.add_sub_cancel_left] at cert
    exact ⟨_,S,cert⟩
  intro lt
  obtain ⟨R,nn,pay,bound⟩ := last lt
  exact (L.shortEnd (h:=lag-g) e (one g le_rfl) a (free g le_rfl) (stop g le_rfl) lo hi
    (by omega) (by omega) (helpers g le_rfl 0 0) R nn pay).trans bound
#print axioms sequenceBound
end Terms
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
