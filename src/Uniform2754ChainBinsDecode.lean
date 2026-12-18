import Uniform2754ChainBinsNine
import Uniform2754ChainBinsBound
import Uniform2754SmallProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory Uniform2754.ChainActive Uniform2754.ChainMask
open Uniform2754.Small.Digits
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option exponentiation.threshold 50000
open scoped Classical

def decode (size : ℕ) (on : Bool) (a : ℕ) : ℤ :=
  (if on then ((a / 2^48:ℕ):ℤ) else 0) + ((a % 2^24:ℕ):ℤ) * Uniform2754.Small.Digits.cell +
    ((a / 2^24 % 2^24:ℕ):ℤ) * (Uniform2754.Small.Digits.cell:ℤ)^(size+1)

def product9 (size : ℕ) (on : Bool) (a : Nine) (k t l : ℕ) :=
  decode size on a.center ^ k * decode size on a.entrant ^ t * decode size on a.special ^ l

theorem unpack (a b c : ℕ) (ha : a < 2^24) (hb : b < 2^24) :
    let z := a + 2^24*b + 2^48*c
    z / 2^48 = c ∧ z % 2^24 = a ∧ z / 2^24 % 2^24 = b := by
  dsimp
  omega

theorem chargeSmall (u b : ℕ) (c : Kind) (hc : c = .center ∨ c = .free) :
    (∑ j : Options u b c, unitCost false false 0 c (move j)) ≤ 512 := by
  rcases hc with rfl|rfl
  · exact (centerBound u b).trans (by decide)
  refine (slotBound _ (unitCost false false 0 .free)).trans ?_
  rw [choices,if_neg (by decide)]
  have h : starts u b ≤ 4 := by unfold starts;split_ifs <;> decide
  generalize starts u b = x at *
  interval_cases x <;> decide +kernel

theorem roleSmall (r i : ℕ) : Uniform2754.ChainActive.role r i ≤ 4 := by
  unfold Uniform2754.ChainActive.role
  split <;> (try split_ifs) <;> decide

theorem entrySmall (u b r : ℕ) (S : Finset ℕ) (t : Quad) (c y : Kind)
    (hc : c = .center ∨ c = .free) :
    Uniform2754.ChainActive.entries u b c (Uniform2754.ChainActive.role r) S y t < 2^24 := by
  have h (a : Uniform2754.ChainMask.Route) :
      Uniform2754.ChainMask.column (Paths.cap b) (Paths.vec b) a t ≤ 2048 := by
    rw [Uniform2754.ChainMask.column,lookup_eq (Paths.cap b) (Paths.vec b) (fun z i => Paths.bounded b z _)]
    split
    · exact (card_le_univ _).trans ((Fintype.card_fin _).le.trans (Paths.limits b).2)
    exact Nat.zero_le _
  have g (x : Paired.Choice) :
      Uniform2754.ChainActive.scalar false false 0 S c y x ≤ unitCost false false 0 c x := by
    unfold Uniform2754.ChainActive.scalar
    split
    · refine le_trans (Nat.mul_le_mul_right _ (show (∏ i ∈ S, if (x.run.atSlot i).central then (0:ℕ) else 1) ≤ 1 from ?_)) (one_mul _).le
      exact prod_le_one' (fun i _ => by split <;> decide)
    exact Nat.zero_le _
  have k := Nat.mul_le_mul_left 2048 (Nat.mul_le_mul_right 4 (chargeSmall u b c hc))
  rw [sum_mul,mul_sum] at k
  refine lt_of_le_of_lt (le_trans ?_ k) (by decide)
  exact sum_le_sum fun i _ => Nat.mul_le_mul (h _) (Nat.mul_le_mul (g _) (roleSmall _ _))

theorem decodeEq (size : ℕ) (on : Bool) (u b r : ℕ) (S : Finset ℕ) (t : Quad) (c : Kind)
    (hc : c = .center ∨ c = .free) :
    decode size on (threeEntries u b r S t c) =
      Uniform2754.Small.Digits.lane size on (fun y => Uniform2754.ChainActive.entries u b c
        (Uniform2754.ChainActive.role r) S y t) := by
  rw [triple _ _ _ ⟨entryZero _ _ _ _ _ _ _ (by decide) (by decide) (by decide),
    entryZero _ _ _ _ _ _ _ (by decide) (by decide) (by decide),
    entryZero _ _ _ _ _ _ _ (by decide) (by decide) (by decide)⟩]
  have e := unpack _ _ (Uniform2754.ChainActive.entries u b c (Uniform2754.ChainActive.role r) S .center t)
    (entrySmall u b r S t c .one hc) (entrySmall u b r S t c .two hc)
  simp only [decode,threeEntries,three,e.1,e.2.1,e.2.2]

#print axioms decodeEq
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
