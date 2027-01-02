import Uniform2754ChainWarmProofTrace
import Uniform2754ChainWarmProofRound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (Current)
namespace Forward
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
def wild (q scale : ℕ) (w : ℕ → ℕ) : SumAt Row := fun f =>
  ∑ l ∈ range (q+1),(w l:ℚ)/scale * f (.inr l)

def bandWeight (n h y : ℕ) :=
  (min n 2).choose h * 4^h * ((n-min n 2).choose y * 2^y)

def projected (q k : ℕ) (M : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  ∑ l ∈ range (q+1), ∑ h ∈ range (min (q-l) 2+1), ∑ y ∈ range ((q-l)-min (q-l) 2+1),
    if h+y < k ∧ j ≤ l+(h+y) then w l * bandWeight (q-l) h y * M l (h+y) j else 0

theorem wildStep {scale den : ℕ} (hd : 0 < den) (hs : 0 < scale)
    (u k q p : ℕ) (A : PairCharges) (K : PolicyRow)
    (M : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ)
    (hM : ∀ l ≤ q, ∀ n ≤ q-l, n < k → ∀ j ≤ l+n,
      majorant A p l n j ≤ (M l n j:ℚ)/den) :
    Below q (push u k q A K p (wild q scale w))
      (wild q scale (fun j => up (projected q k M w j) den 1)) := by
  intro f nn
  simp only [wild,push,rank,arrive,fallback,banded,lift,scan,Nat.zero_add]
  refine le_trans (b:=∑ j ∈ range (q+1),
    ((projected q k M w j:ℚ)/den)/scale * f (.inr j)) ?_ ?_
  · simp only [projected,Nat.cast_sum,sum_div,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro l hl
    rw [mem_range] at hl
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro h hh
    rw [mem_range] at hh
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro y hy
    rw [mem_range] at hy
    have fit : h+y ≤ q-l := by omega
    by_cases small : h+y < k
    · rw [if_pos small]
      simp only [mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (range_mono (show l+(h+y)+1 ≤ q+1 by omega)) ?_)
      · apply sum_le_sum
        intro j hj
        rw [mem_range] at hj
        rw [if_pos ⟨small,by omega⟩]
        refine le_trans (b:=(w l:ℚ)/scale * (Cohorts.unit (min (q-l) 2) 4 h *
            (Cohorts.unit (q-l-min (q-l) 2) 2 y * ((M l (h+y) j:ℚ)/den * f (.inr j))))) ?_ ?_
        · unfold Cohorts.unit
          iterate 3 apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (hM l (by omega) _ fit small _ (by omega)) (nn (.inr j) trivial)
        unfold Cohorts.unit bandWeight
        push_cast
        exact le_of_eq (by ring)
      intro j hj out
      rw [mem_range] at out
      simp [show ¬ j ≤ l+(h+y) by omega]
    simp [small]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (nn (.inr j) trivial)
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [Nat.cast_one,div_one] using (upTight (projected q k M w j) hd (show 0 < 1 by decide)).1

#print axioms wildStep

def both (P : Shelf) (den u p l n t j : ℕ) :=
  let x : Key := ⟨l,n,t,0,0,0,0⟩
  price P den u p x false j + price P den u p x true j

theorem majorBound (P : Shelf) (den u p l n j z : ℕ)
    (all : ∀ t ≤ n, both P den u p l n t j ≤ z) :
    majorant (lanes P den u) p l n j ≤ (z:ℚ)/den := by
  unfold majorant peak
  apply max_le (by positivity)
  apply Finset.sup'_le
  intro t ht
  have a := all t (Nat.lt_succ_iff.mp (mem_range.mp ht))
  let x : Key := ⟨l,n,t,0,0,0,0⟩
  change lanes P den u (index p) ∅ x.live x.arrivals x.late j false +
      lanes P den u (index p) ∅ x.live x.arrivals x.late j true ≤ _
  rw [←priceEq,←priceEq,←add_div]
  change price P den u p x false j + price P den u p x true j ≤ z at a
  exact div_le_div_of_nonneg_right (by exact_mod_cast a) (by positivity)
end

section
def initialMark (l : ℕ) : Marked := ⟨⟨l,0,0,0⟩,0,0,0⟩

def seedMass (u q l : ℕ) := q.choose l * (u-1)^(q-l)

def seedTable (u q scale : ℕ) (K : PolicyRow) : SumAt Row := fun c =>
  ∑ l ∈ range (q+1), if l = 0 then 0 else
    if K 7 (initialMark l) then (seedMass u q l:ℚ) / u^q * c (.inl (initialMark l))
    else (up (seedMass u q l) (u^q) scale:ℚ) / scale * c (.inr l)

theorem seedRound {u q scale : ℕ} (K : PolicyRow) (hu : 0 < u) (hs : 0 < scale) :
    Below q (seed u q K) (seedTable u q scale K) := by
  intro c nn
  unfold seed rootMix seedTable
  rw [Finset.sum_div]
  apply sum_le_sum
  intro l hl
  by_cases z : l = 0
  · simp [z]
  simp only [if_neg z]
  change (q.choose l : ℚ) * (((u-1 : ℕ):ℚ)^(q-l) * c (chooseRow K 7 (initialMark l))) / (u:ℚ)^q ≤ _
  rw [←mul_assoc,←Nat.cast_pow,←Nat.cast_mul,←Nat.cast_pow]
  change ((seedMass u q l:ℚ) * c (chooseRow K 7 (initialMark l))) / ((u^q:ℕ):ℚ) ≤ _
  rw [mul_div_right_comm]
  unfold chooseRow
  split
  · simp only [Nat.cast_pow,le_refl]
  exact mul_le_mul_of_nonneg_right (upTight _ (by positivity) hs).1 (nn (.inr l) trivial)

#print axioms seedRound

theorem Below.plus {q : ℕ} {a b c d : SumAt Row} (x : Below q a b) (y : Below q c d) :
    Below q (a+c) (b+d) :=
  fun g nn => add_le_add (x g nn) (y g nn)

theorem Below.trans {q : ℕ} {a b c : SumAt Row} (x : Below q a b) (y : Below q b c) :
    Below q a c :=
  fun g nn => (x g nn).trans (y g nn)

theorem parallel {u k q p : ℕ} {A : PairCharges} {K : PolicyRow}
    {a b c d : SumAt Row}
    (x : Below q (push u k q A K p a) b)
    (y : Below q (push u k q A K p c) d) :
    Below q (push u k q A K p (a+c)) (b+d) := x.plus y
end

def Dominates {α : Type} (a b : SumAt α) :=
  ∀ f : α → ℚ, (∀ x, 0 ≤ f x) → a f ≤ b f

def Guarded (q : ℕ) (a : SumAt Row) :=
  ∀ f : Row → ℚ, (∀ x, Safe q x → 0 ≤ f x) → a (fun x => max 0 (f x)) = a f

theorem guardMixed {q scale : ℕ} {I : Finset Marked} (w : Marked → ℕ)
    (a : ℕ → ℕ) (d : ℕ) (hs : ∀ s ∈ I, Sound s q) :
    Guarded q (rowMass I w d + wild q scale a) := by
  intro f nn
  simp only [Pi.add_apply,rowMass,wild]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [max_eq_right (nn (.inl i) (hs _ hi))]
  apply sum_congr rfl
  intro l _
  rw [max_eq_right (nn (.inr l) trivial)]

theorem chargedNN (P : Shelf) (unit u : ℕ) (b : Fin 11) (l n t j : ℕ) (z : Bool) :
    0 ≤ lanes P unit u b ∅ l n t j z := by
  unfold lanes
  split <;> positivity

def rankAt (P : Shelf) (unit u p : ℕ) (K : PolicyRow) (g : Row → ℚ) : Slot → ℚ
  | .inr _ => 0
  | .inl x => ∑ j ∈ range (x.live+x.arrivals+1),
      let a := lanes P unit u (index p) ∅ x.live x.arrivals x.late j
      a false * g (chooseRow K p (x.next j 0)) + a true * g (chooseRow K p (x.next j 1))

theorem rankAtNN (P : Shelf) (unit u p : ℕ) (K : PolicyRow) (g : Row → ℚ)
    (nn : ∀ r, 0 ≤ g r) (x : Slot) : 0 ≤ rankAt P unit u p K g x := by
  cases x with
  | inr _ => exact le_rfl
  | inl _ =>
    rw [rankAt]
    exact sum_nonneg fun j _ => add_nonneg
      (mul_nonneg (chargedNN ..) (nn _)) (mul_nonneg (chargedNN ..) (nn _))

theorem completed (P : Shelf) (unit u p k q : ℕ) (K : PolicyRow)
    (I : Finset Marked) (w : Marked → ℕ) (d : ℕ) (J : Finset Key) (v : Key → ℕ) (e : ℕ)
    (T : SumAt Row) (guard : Guarded q T)
    (age : Dominates (arrive u k q p (rowMass I w d)) (keyMass J v e))
    (price : Dominates (rank k q (lanes P unit u) K p (keyMass J v e)) T) :
    Below q (push u k q (lanes P unit u) K p (rowMass I w d)) T := by
  intro f nn
  let g := fun x => max 0 (f x)
  have ng : ∀ r, 0 ≤ g r := fun r => le_max_left ..
  have ag := age _ (rankAtNN P unit u p K g ng)
  have a : push u k q (lanes P unit u) K p (rowMass I w d) g ≤
      rank k q (lanes P unit u) K p (keyMass J v e) g := ag
  have h := a.trans (price g ng)
  rw [show T g = T f from guard f nn] at h
  refine le_trans ?_ h
  simp only [push,rank,arrive,rowMass,planned,dualScan,scan]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr := currentPos u (index p)
  iterate 5
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  split
  · apply sum_le_sum
    intro j _
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right ..) (chargedNN ..))
      (mul_le_mul_of_nonneg_left (le_max_right ..) (chargedNN ..))
  exact le_rfl
