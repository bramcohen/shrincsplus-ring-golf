import Uniform2754ChainRepairOuter
import Uniform2754ChainRepairFourJoin
import Uniform2754ChainRepairGrids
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


namespace Plan
open Coins Coins.Integers
variable {q z j m : ℕ} {p : ℚ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

inductive Projected (n : ℕ) : ℕ → (ℕ → ℕ) → Prop where
 | early {q z : ℕ} (A : Coins.Integers.Archive) (e : n ≤ q) (valid : Wave.valid q z) (proof : Coins.Integers.Good q z A) :
    Projected n 28 A.value28
 | middle {q z : ℕ} (A : Coins.Integers.Archive) (e : n ≤ q) (valid : Wave.valid q z) (proof : Coins.Integers.Good q z A) :
    Projected n 32 A.value32
 | late {q : ℕ} {v : ℕ → ℕ} (Y : Coins.Integers.Profile) (E : Coins.Integers.Sheet) (e : n ≤ q) (u : Coins.Integers.upper40 Y q) (x : Coins.Integers.upper36 Y E q)
    (proj : ∀ j ≤ n,Coins.Integers.alloc E j ≤ v j) : Projected n 36 v
 | last {q : ℕ} {v : ℕ → ℕ} (Y : Coins.Integers.Profile) (e : n ≤ q) (u : Coins.Integers.upper40 Y q)
    (proj : ∀ j ≤ n,Coins.Integers.alloc (Coins.Integers.front40 Y) j ≤ v j) : Projected n 40 v

theorem pooledPrice {v : ℕ → ℕ} (cert : Projected n B v)
    (lo : 29 ≤ n) (hi : n ≤ 73) (sub : s⊆slotsHere d.w.width d.w.depth)
    (h : loose (B/4) d.Q) (g : ∀ i,loose (B/4) (d.A i))
    (Z : Scale) (zero : ∀ r,Z.V r 0=0)
    (route : Route n (j+1) m p) (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12 ≤ B) :
    avg (fun x => probability (d.permit s x))  ≤ 
      (∑ a : ↥s ↪ Fin n,d.baseMass a) * totalCensus n (j+12) B m p Z s (Coins.Integers.census v) := by
  cases cert with
  | early A e valid proof =>
     exact d.repairedPrice (.inl rfl) sub e valid Z zero lo hi (pathNN route) route start stop cut h g
       (Coins.Integers.priceBoth _ _ _ k e A proof).1
  | middle A e valid proof =>
     exact d.repairedPrice (.inr rfl) sub e valid Z zero lo hi (pathNN route) route start stop cut h g
       (Coins.Integers.priceBoth _ _ _ k e A proof).2
  | late Y E e u x proj =>
     exact d.landingPrice (on36 n k) lo hi sub h g
       (at36 (Coins.Integers.twoBills _ _ e Y E Coins.Integers.keys u x) (Coins.Integers.allocateBound E _ _ proj))
       Z zero (pathNN route) route start stop cut (by decide)
  | last Y e u proj =>
     exact d.landingPrice (Coins.Forty.on40 n k) lo hi sub h g
       (Forty.at40 (Coins.Integers.rates40 Y _ Coins.Integers.keys u _ proj e))
       Z zero (pathNN route) route start stop cut (by decide)
#print axioms pooledPrice

theorem suffixPrice {c : ℚ} (hc : 1 ≤ c) {v : ℕ → ℕ} (cert : Projected n B v)
    (lo : 29 ≤ n) (hi : n ≤ 73)
    (h : loose (B/4) d.Q) (g : ∀ i,loose (B/4) (d.A i))
    (Z : Scale) (zero : ∀ r,Z.V r 0=0)
    (route : Route n (j+1) m p) (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12 ≤ B) :
    d.weight c ≤ d.costSum c (j+12) B m p Z (Coins.Integers.census v) := by
  rw [←d.regrouped]
  exact d.window hc _ (fun _ sub => d.pooledPrice cert lo hi sub h g Z zero route start stop cut)
#print axioms suffixPrice
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

