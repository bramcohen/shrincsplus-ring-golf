import Uniform2754OrderedTermsTail
import Uniform2754OrderedSwitchedLimit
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


def Fits (e : Option (Fin n) ≃ Fin (n+1)) (a : Fin n) (i s g lag : ℕ) (cost : ℚ) :=
  ∃ (priorCost lastCost : ℚ),
    (0 < min g lag → (L.retired a i s g).priced s priorCost) ∧
    (lag ≤ g → (L.active a i s g e).priced s lastCost) ∧
    (g < lag → ∃ R : ℕ → ℚ,(∀ j ≤ lag-g,0 ≤ R j) ∧
      (∀ j ≤ lag-g,(L.finished a i s g (lag-g) j e).priced s (R j)) ∧
      portionTotal (lag-g) R ≤ lastCost) ∧
    prefixBill (fun _ => priorCost) (min g lag) + lastCost / 2^min g lag ≤ cost

theorem combined (e : Option (Fin n) ≃ Fin (n+1))
    (one : (Fintype.piFinset (tickets U)).Nonempty)
    (a : Fin n) (z : Core k) (ranks : Ranks (Fin n)) (x : Ticket)
    (lo : 26 ≤ p.val) (hi : 4*B≤32) (short : lag≤3) (small : g≤8)
    (time : 4*B=p.val+1+lag)
    (closed : Closed (routeOf k) (U a) (p.val+1+g))
    (edge : ∀ y∈U a,markAt (routeOf k y) (routeOf k z) p.val g (size g))
    (helpers : ∀ y : Ticket,Paired.Forest.Prefix (p.val+1) (routeOf k z) (Event.path k y) →
      ∀ G d,L.readyExcept (Event.path k y) (4*B) G d U a)
    {cost : ℚ} (fit : L.Fits e a p.val (4*B) g lag cost) :
    switched p B z ranks x U a g ≤ cost := by
  obtain ⟨early,tail,pre,activeFee,last,limit⟩ := fit
  have free := visibleCore closed le_rfl (by omega)
  refine le_trans (switchedLimit (lag:=lag) p U a z ranks x (by omega) _ _ ?_) limit
  intro X stop follows
  have marked (d) (le : d ≤ g) (y) (hy : y∈U a) :
      markAt (routeOf k y) (Event.path k (X d)) p.val g (size g) := by
    have h := edge y hy
    have eq := follows d le
    unfold markAt Reentry.Partial.frame Sibling at h ⊢
    rw [eq.1 p.val (by omega),eq.2 p.val (by omega)] at h
    exact h
  refine ⟨?_,?_,?_⟩
  · intro d hd
    exact L.prior one a (stop d (by omega)) (by omega) (by omega) lo (by omega)
      (by omega) small closed (marked d (by omega)) (helpers _ (follows d (by omega)) 0 0)
      (pre (by omega))
  · intro le
    exact L.post e one a free X stop le lo (by omega) short small time closed marked
      (fun d hd _ => helpers _ (follows d hd) _ _) (activeFee le)
  intro lt
  obtain ⟨R,nn,pay,bound⟩ := last lt
  exact (L.shortEnd (h:=lag-g) e one a free (stop g le_rfl) lo hi (by omega) (by omega)
    (helpers _ (follows g le_rfl) 0 0) R nn pay).trans bound
#print axioms combined
end Terms
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
