import SiblingFamily
import SiblingPrefix
namespace Short2755.Primary.Trio.Track.Both
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
attribute [local instance] prefixes
def rising (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => max 0 (f 0)
  | n+1 => max (rising f n) (f (n+1))

theorem above (f : ℕ → ℚ) (n : ℕ) : f n ≤ rising f n := by
  cases n <;> rw [rising] <;> exact le_max_right _ _

theorem inc (f : ℕ → ℚ) : Monotone (rising f) :=
  monotone_nat_of_le_succ fun n => by rw [rising]; exact le_max_left _ _

variable (i : Fin 31) (x : Phys)
def rankCharge (v : Helpers i) (R : Matrix (load i)) :=
  rising (fun n => coin n (highPair (prefixPrice i x v R) []))

theorem coverPrefix (hi : layer i = 0) (v : Helpers i) :
    Envelope i x v (rankCharge i x v) := by
  constructor
  · intro R n
    unfold rankCharge
    exact le_trans (show 0 ≤ rising _ 0 by rw [rising]; exact le_max_left _ _) (inc _ (Nat.zero_le n))
  · intro R
    exact inc _
  · intro R B h
    refine ⟨prefixPrice i x v R,[],?_,?_,fun n _ => above _ n⟩
    · unfold prefixPrice
      exact mul_nonneg (div_nonneg (ActiveCert.positive i) (by positivity))
        (prod_nonneg fun _ _ => umean_nonneg fun _ => by split <;> norm_num)
    · simpa only [List.map_nil,List.prod_nil,mul_one] using prefixBound i x v R hi B h

def wrapCost (hx : border x) :=
  ∑ r : Prefix i x, umean (Matrix (load i)) (fun R =>
    polynomial i x hx (rep i x r) (rankCharge i x (rep i x r) R))

theorem wrapBound (hi : layer i = 0) (small : load i ≤ 18) (hx : border x) :
    siblingBill i x ≤ wrapCost i x hx :=
  familyBound i x hi small hx _ (fun _ => coverPrefix i x hi _)

theorem siblingRows (hi : layer i = 0) (small : load i ≤ 18) {a b : ℕ}
    (regular : ∀ p, ¬ Trio.exceptional p → siblingBill i p ≤ ActiveCert.size i / 2^48 * scaledOut a)
    (wrap : ∀ p (h : Trio.exceptional p), wrapCost i p (atSeam p h) ≤ ActiveCert.size i / 2^48 * scaledOut b) :
    siblingBound i a b := by
  intro p
  unfold Trio.envelope
  split
  next h => exact (wrapBound i p hi small (atSeam p h)).trans (wrap p h)
  next h => exact regular p h

#print axioms siblingRows
end
end Short2755.Primary.Trio.Track.Both
