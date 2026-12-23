import Uniform2754LightSupportedJ

/-! UNTESTED. Bound one near price with natural-number loops. The
weight and fee callbacks take the four-bit mask index directly.
Unsupported masks require no bound. A zero weight skips both lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

structure NearInputs where
  hot : ℕ → ℕ → ℕ
  quiet : ℕ → ℕ → ℕ
  weight : ℕ → ℕ → ℕ
  fee : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def NearInputs.price (U : NearInputs) (n b A i j : ℕ) : ℕ :=
  let gap := b-A-i-j
  _root_.Uniform2754.LightCost.sumTo (fun s =>
    _root_.Uniform2754.LightCost.sumTo (fun m =>
      lanePay (U.weight s m) fun _ =>
        _root_.Uniform2754.LightCost.sumTo (fun t =>
          _root_.Uniform2754.LightCost.sumTo (fun k =>
            lanePay (U.hot t k) (fun _ => U.fee s m (i+t) (t-1) (j+k) gap) +
            lanePay (U.quiet t k) (fun _ => U.fee s m (i+t) t (j+k) gap))
            (A-t+1)) (min A (25-i)+1)) 16) (n+1)

theorem tableJ_le_price (T : FeeTable) (i : Fin 3) (q : ℕ) (inc fst : Bool)
    (w : Window) (E L : ℕ) (d : Fin 4) (a j : ℕ) (U : NearInputs)
    (lanes : ∀ t ≤ min w.x (25-a), ∀ k ≤ w.x-t,
      hotRows q d (WideFinal.advance w E L) 0 0 t k ≤ U.hot t k ∧
      quietRows q d (WideFinal.advance w E L) 0 0 t k ≤ U.quiet t k)
    (entries : ∀ s ≤ w.k+E+L, ∀ m < 16,
      let mask := LightMaskList.maskOf m
      let due := Partial.due inc d mask
      let b := q-(w.k+E+L)
      d ∈ mask → (fst = false ∨ due.Nonempty) →
      s+b+due.card ≤ q → due.card*2 ≤ E+L → E+L < 26+due.card*2 →
      WideFinal.weight 5 (Event.width i) w.k (fun t => if t then L else E)
        q b (E+L) s due mask ≤ U.weight s m ∧
      (∀ t ≤ min w.x (25-a), ∀ k ≤ w.x-t, ∀ y ≤ t,
        T d mask b s (a+t) y (j+k) (b-w.x-a-j) ≤ U.fee s m (a+t) y (j+k) (b-w.x-a-j))) :
    tableJ T i q inc fst w E L d a j ≤ U.price (w.k+E+L) (q-(w.k+E+L)) w.x a j := by
  rw [← supportedJ_eq]
  simp only [supportedJ, supportedPay, NearInputs.price, lightSumTo_eq, lanePay_eq]
  refine sum_le_sum fun s hs => sum_le_sum fun m hm => ?_
  split
  · rename_i selected
    split
    · rename_i supported
      obtain ⟨hw, hf⟩ := entries s (Nat.le_of_lt_succ (mem_range.mp hs)) m
        (mem_range.mp hm) selected.1 selected.2 supported.1 supported.2.1 supported.2.2
      refine Nat.mul_le_mul hw ?_
      unfold tableKernel triangleKernel
      refine sum_le_sum fun t ht => sum_le_sum fun k hk => ?_
      have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
      have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
      obtain ⟨hot, quiet⟩ := lanes t ht' k hk'
      exact Nat.add_le_add (Nat.mul_le_mul hot (hf t ht' k hk' (t-1) (Nat.sub_le _ _)))
        (Nat.mul_le_mul quiet (hf t ht' k hk' t le_rfl))
    · exact Nat.zero_le _
  · exact Nat.zero_le _

#print axioms tableJ_le_price

/-- Only the bits strictly below the owner can contribute to its due
count. The incoming flag occupies the remaining position. -/
def duePop (inc : Bool) (d : Fin 4) (m : ℕ) : ℕ :=
  let p := m % 2^d.val
  inc.toNat + (p.testBit 0).toNat + (p.testBit 1).toNat + (p.testBit 2).toNat

theorem duePop_eq : ∀ (inc : Bool) (d : Fin 4), ∀ m < 16,
    duePop inc d m = (Partial.due inc d (LightMaskList.maskOf m)).card := by
  decide +kernel

def NearInputs.guarded (U : NearInputs) (q b n : ℕ) (inc fst : Bool) (d : Fin 4) :
    NearInputs :=
  { U with weight := fun s m =>
      let r := duePop inc d m
      if m.testBit d.val = true ∧ (fst = false ∨ 0 < r) ∧
          s+b+r ≤ q ∧ r*2 ≤ n ∧ n < 26+r*2 then U.weight s m else 0 }

#print axioms duePop_eq

theorem tableJ_le_guardedPrice (T : FeeTable) (i : Fin 3) (q : ℕ) (inc fst : Bool)
    (w : Window) (E L : ℕ) (d : Fin 4) (a j : ℕ) (U : NearInputs)
    (lanes : ∀ t ≤ min w.x (25-a), ∀ k ≤ w.x-t,
      hotRows q d (WideFinal.advance w E L) 0 0 t k ≤ U.hot t k ∧
      quietRows q d (WideFinal.advance w E L) 0 0 t k ≤ U.quiet t k)
    (entries : ∀ s ≤ w.k+E+L, ∀ m < 16,
      let mask := LightMaskList.maskOf m
      let due := Partial.due inc d mask
      let b := q-(w.k+E+L)
      d ∈ mask → (fst = false ∨ due.Nonempty) →
      s+b+due.card ≤ q → due.card*2 ≤ E+L → E+L < 26+due.card*2 →
      WideFinal.weight 5 (Event.width i) w.k (fun t => if t then L else E)
        q b (E+L) s due mask ≤ U.weight s m ∧
      (∀ t ≤ min w.x (25-a), ∀ k ≤ w.x-t, ∀ y ≤ t,
        T d mask b s (a+t) y (j+k) (b-w.x-a-j) ≤ U.fee s m (a+t) y (j+k) (b-w.x-a-j))) :
    tableJ T i q inc fst w E L d a j ≤
      (U.guarded q (q-(w.k+E+L)) (E+L) inc fst d).price (w.k+E+L) (q-(w.k+E+L)) w.x a j := by
  refine tableJ_le_price T i q inc fst w E L d a j
    (U.guarded q (q-(w.k+E+L)) (E+L) inc fst d) lanes ?_
  intro s hs m hm
  dsimp only
  intro hd active fit lo hi
  obtain ⟨hw, hf⟩ := entries s hs m hm hd active fit lo hi
  refine ⟨?_, hf⟩
  have bit : m.testBit d.val = true := (mem_filter.mp hd).2
  have pos : fst = false ∨ 0 < (Partial.due inc d (LightMaskList.maskOf m)).card :=
    active.imp_right Finset.card_pos.mpr
  simp only [NearInputs.guarded, duePop_eq inc d m hm, if_pos (And.intro bit
    (And.intro pos (And.intro fit (And.intro lo hi))))]
  exact hw

#print axioms tableJ_le_guardedPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
