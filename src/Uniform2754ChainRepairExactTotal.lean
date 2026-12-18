import Uniform2754ChainRepairExactPeel
import Uniform2754ChainRepairLaneBound
import Uniform2754ChainRepairReceipt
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


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths

def uniformPrice (j : Fin 11) (P : Ask) (N k d : ℕ) :=
  avg (fun b : Rank8 j => many (applyOne j (vec j.val b)) (P N (k+d)) k d 0 univ)

theorem quantitative (j : Fin 11) (P : Ask) (N : ℕ) (h : K⊆A) :
    proposal (4*j.val) N A K P=uniformPrice j P N K.card (A.card-K.card) := by
  rw [twoAverages,uniformPrice,Nat.add_sub_of_le (card_le_card h)]
  apply congrArg avg
  funext b
  exact bySize (applyOne j (vec j.val b)) (precise (4*j.val) (vec j.val b))
    (exactNil _ _) (fun {_ _ _} => exactPeel _ _) h _

def chart (j : Fin 11) (c : ℕ) (P : Ask) : Supply :=
  fun N k d => if k+d<c then uniformPrice j P N k d else byCount P N k d

theorem tabled (j : Fin 11) (mid : j.val=7 ∨ j.val=8) (c : ℕ) (P : Ask) (G : Supply)
    (check : ∀ N≤n,∀ k d,k+d≤N → chart j c P N k d ≤ G N k d) :
    acceptsRuns n (4*j.val) P G := by
  apply either (n:=n) (s:=4*j.val) (by omega) P G c
  · intro N a k d b e
    simpa only [chart,if_neg (not_lt_of_ge e)] using check N a k d b
  intro U A K h m l
  have u := check U.card (by simpa using card_le_univ U) K.card (A.card-K.card)
    (by rw [Nat.add_sub_of_le (card_le_card h)];exact card_le_card m)
  rw [chart,if_pos (show K.card+(A.card-K.card)<c by rw [Nat.add_sub_of_le (card_le_card h)];exact l)] at u
  rw [quantitative j P U.card h]
  exact u

theorem closing (j : Fin 11) (mid : j.val=7 ∨ j.val=8) (c : ℕ) (q z : ℕ)
    (E O : ℕ → ℕ → ℚ) (P : Ask) (G : Supply)
    (p : ∀ k l,0≤E k l) (a : numerical q z n (4*j.val) E P)
    (check : ∀ N≤n,∀ k d,k+d≤N → chart j c P N k d ≤ G N k d)
    (m : acceptTotals n G O) : BlockBook q z n (4*j.val) E O P G :=
  ⟨p,a,tabled j mid c P G check,m⟩
#print axioms closing
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

