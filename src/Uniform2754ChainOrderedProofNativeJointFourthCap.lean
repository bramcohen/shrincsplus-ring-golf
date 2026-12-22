import Uniform2754ChainFootprintFourthCost
import Uniform2754ChainOrderedProofNativeRolling

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Joint
open Contacts Paths Finset Batch Ending Gather.Fourth
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option Elab.async false

def cap (d : ℕ) (w : ℕ → ℕ) :=
  (range (d+1)).sup fun e => (w e + d.choose e - 1) / d.choose e

theorem cap_covers (d : ℕ) (w : ℕ → ℕ) (e : ℕ) (le : e ≤ d) :
    w e ≤ cap d w * d.choose e := by
  have pos := Nat.choose_pos le
  have bound : (w e + d.choose e - 1) / d.choose e ≤ cap d w :=
    Finset.le_sup (f:=fun a => (w a+d.choose a-1)/d.choose a) (mem_range.mpr (Nat.lt_succ_of_le le))
  have q := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le bound)
  rw [Nat.succ_mul] at q
  omega

variable {A : Deck} {F : Gather.Fourth.Rates} {X : Library 28}

def hybrid (F : Gather.Fourth.Rates) (X : Library 28) (t b n k d : ℕ) (i : Bool)
    (J : TailTable) (w : ℕ → ℕ) :=
  if k+d<t then Contract.shell b n k d J (X k i) w
  else (16*radix b)^(n-(k+d)) * (cap d w *
      ∑ s ∈ range (k+d+1), F k d i s * J false (k+d) s)

theorem hybrid_le (ok : Gather.Fourth.Direct A 28 F) (fit : Matches A 28 (cells X))
    (t b n k d : ℕ) (i : Bool) (J : TailTable) (w : ℕ → ℕ)
    (hk : k+d≤28) (same : ∀ o a, t≤a → J o a=J false a) :
    Contract.shell b n k d J (X k i) w ≤ hybrid F X t b n k d i J w := by
  unfold hybrid
  split
  · exact le_rfl
  next h =>
    rw [Contract.shell]
    apply Nat.mul_le_mul_left
    rw [←dot_eq A 28 (cells X) F ok fit k d i (J false (k+d))
      (fun e => cap d w * d.choose e) (cap d w) hk (fun _ _ => rfl)]
    refine sum_le_sum fun o _ => ?_
    rw [Contract.feeEq,min_eq_right (by omega : k+d+1≤29),same o _ (by omega)]
    exact sum_le_sum fun e he =>
      Nat.mul_le_mul_right _ (cap_covers d w e (Nat.le_of_lt_succ (mem_range.mp he)))

def charge (F : Gather.Fourth.Rates) (X : Library 28) (t u b n k : ℕ) (i : Bool)
    (L : List Packed.Pair) (J : TailTable) :=
  if k+L.length≤n ∧ n≤28 ∧ 0<den u b then
    ∑ d ∈ range (L.length+1), den u b^(n-d) *
      hybrid F X t b n k d i J (fun e => Contract.extractFast L n (Kernel.slot n d e))
  else Contract.cost u b n 3 k i L J X

theorem charge_le (ok : Gather.Fourth.Direct A 28 F) (fit : Matches A 28 (cells X))
    (t u b n k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable)
    (same : ∀ o a, t≤a → J o a=J false a) :
    Contract.cost u b n 3 k i L J X ≤ charge F X t u b n k i L J := by
  unfold charge
  split
  · next h =>
    rw [Contract.cost,if_pos (by omega : 1<3 ∧ L.length≤n ∧ 0<den u b)]
    simp only [Contract.extractFastEq]
    refine sum_le_sum fun d hd => Nat.mul_le_mul_left _ ?_
    have := mem_range.mp hd
    exact hybrid_le ok fit _ _ _ _ _ _ _ _ (by omega) same
  exact le_rfl
#print axioms charge_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Joint
