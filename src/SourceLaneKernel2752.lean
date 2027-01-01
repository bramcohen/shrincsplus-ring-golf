import SourceTariffDigit2752
import SourceLaneTriangle2752
import SourceLaneIndices2752
import RetainFactored2752
import RetainEmit2752

/-! SourceLean2752.md, One recent-count argument in the factored callback. -/
namespace RetainPacked2752.LaneFold
open Finset Products
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots (tariffDigit tariffDigit_eq)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources (triangleKernel)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def profile (w : State) : State := ⟨w.k,w.x,0,0,w.tx,0,0⟩

theorem hot_profile (q : Nat) (d : Fin 4) (w : State) (quiet : Bool) :
    hot q d (profile w) quiet = hot q d w quiet := by
  funext t k
  simp [hot, allowed, profile, hotPack, both]

#print axioms hot_profile

variable (q : ℕ) (ledger : List (List ℕ)) (T : Tables) (d : Fin 4) (m r b s A : ℕ)

def quoteAt (i j t k : ℕ) (quiet : Bool) :=
  let p := i+t
  let D := j+k
  let y := if quiet then t else t-1
  tariffCeil q D (tariffDigit D (q-b-s) (s+p) (b-p-D) 16
    (ticketsAt q T d m r b s p D) (ranksAt T s p y) (basePrice ledger) (A-t-k))

theorem quoteAt_eq (i j t k : ℕ) (quiet : Bool) (hs : s+b ≤ q) (ha : A ≤ b)
    (hi : i ≤ min 25 (b-A)) (hj : j ≤ b-A-i)
    (ht : t ≤ min A (25-i)) (hk : k ≤ A-t) :
    quoteAt q ledger T d m r b s A i j t k quiet =
      callback q (factored q ledger T) d m r b s A (i+t) t quiet (j+k) k := by
  have g := SourceLaneIndices2752.indices q b s A i j t k hs ha hi hj ht hk
  dsimp only at g
  have z : min q (s+(i+t))+(q-s-b+A-t)-k-(q-b+(i+t)) = A-t-k := by omega
  have hz : A-t-k ≤ b-(i+t)-(j+k) := by omega
  simp only [callback, factored, if_pos (And.intro hs g.2), z, quoteAt,
    tariffDigit_eq _ _ _ _ _ _ _ _ _ hz]

def kernel (w : State) (i j : ℕ) :=
  add (fun t => add (fun k =>
    pay (hot q d w false t k) (quoteAt q ledger T d m r b s w.x i j t k false) +
    pay (hot q d w true t k) (quoteAt q ledger T d m r b s w.x i j t k true))
      (w.x-t+1)) (min w.x (25-i)+1)

theorem kernel_eq (w : State) (i j : ℕ) (hs : s+b ≤ q) (ha : w.x ≤ b)
    (hi : i ≤ min 25 (b-w.x)) (hj : j ≤ b-w.x-i) :
    applyState (fun z => kernel q ledger T d m r b s z i j) (profile w) =
    triangleKernel w.x (hot q d w false) (hot q d w true)
      (callback q (factored q ledger T) d m r b s w.x) i j := by
  rw [state_eq]
  simp only [kernel, asSum, pay_mul, hot_profile, triangleKernel]
  change (∑ t ∈ range (min w.x (25-i)+1), ∑ k ∈ range (w.x-t+1),
    hot q d w false t k * quoteAt q ledger T d m r b s w.x i j t k false +
    hot q d w true t k * quoteAt q ledger T d m r b s w.x i j t k true) = _
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun k hk => ?_
  have e := quoteAt_eq q ledger T d m r b s w.x i j t k
  exact congrArg₂ Nat.add
    (congrArg (fun v => hot q d w false t k * v)
      (e false hs ha hi hj (Nat.le_of_lt_succ (mem_range.mp ht)) (Nat.le_of_lt_succ (mem_range.mp hk))))
    (congrArg (fun v => hot q d w true t k * v)
      (e true hs ha hi hj (Nat.le_of_lt_succ (mem_range.mp ht)) (Nat.le_of_lt_succ (mem_range.mp hk))))

#print axioms quoteAt_eq
#print axioms kernel_eq
end RetainPacked2752.LaneFold
