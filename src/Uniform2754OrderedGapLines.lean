import Uniform2754OrderedGapFees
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


namespace Forest.Physical
open Paired.Forest
def kept57 (n j : ℕ) := (kept n j).filter fun i => i.val < 57

theorem smallGap_eq (k : Fin 3) (n j : ℕ) :
    smallGap k n j = commonPrice k n *
      ∑ i ∈ kept57 n j, occurrenceCost (lengthEvent j i) k n := by
  unfold smallGap
  congr 1
  let S := (univ : Finset (Fin 63)).filter fun i => i.val < 57
  have h : kept57 n j ⊆ S := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  rw [sum_subset h (by
    intro i hi off
    apply absent
    by_contra live
    exact off (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,live⟩,(mem_filter.mp hi).2⟩))]
  refine sum_bij (fun i _ => (⟨i.val,by omega⟩ : Fin 63)) ?_ ?_ ?_ ?_
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  · exact fun _ _ _ _ h => Fin.ext (congrArg (fun i : Fin 63 => i.val) h)
  · exact fun i hi => ⟨⟨i.val,(mem_filter.mp hi).2⟩,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

def pooled57 (k : Fin 3) (n j : ℕ) (q : ℚ) :=
  ∃ (b : Fin 11) (c : ℕ), j=4*b.val+c ∧ c<4 ∧
    ∃ (hj : 4*b.val+c<26) (V : Fin 63 → Tier → ℚ) (Q : ℕ → Paired.Scalar)
      (D : ℕ → ℚ) (cut : ℕ),
      (∀ i ∈ kept57 n j,∀ s,0 ≤ V i s) ∧
      (∀ i ∈ kept57 n j,∃ (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11),
        ∀ s,Tier.ok n s → Menu n k hj w hw (b.val+1)
          (forecast n k (4*b.val+c) s) (V i s)) ∧
      Single.Estimate n (Event.width k) cut b c
        (fun g r => ∑ i ∈ kept57 n j,V i (grouping n c g r)) Q D ∧
      commonPrice k n * (Load.unitCap k * Paired.starting (Event.width k) n false (Q 0)) ≤ q

theorem pooled57.bound (lo : 29 ≤ n) (hi : n ≤ 73)
    {q : ℚ} {j : ℕ} (h : pooled57 k n j q) :
    smallGap k n j ≤ q := by
  rw [smallGap_eq]
  obtain ⟨b,c,rfl,hc,hj,V,Q,D,cut,nn,e,x,z⟩ := h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by unfold commonPrice Load.common; positivity)) z
  let S := kept57 n (4*b.val+c)
  have hu : Width (Event.width k) := by unfold Width;fin_cases k <;> decide +kernel
  refine Single.poolPrice (lengthEvent _) S
    (fun i g r => V i (grouping n c (Single.summary b.val g) r)) (by omega) hc
    (fun _ _ _ _ h => h.1.1.1) (fun i h _ _ => nn i h _) ?_ Q (x.toWord hu hi hc)
  intro i h
  obtain ⟨w,hw,t⟩ := e i h
  exact menuPaid lo hi hj hc w hw (V i) t

def individual57 (k : Fin 3) (n j : ℕ) (q : ℚ) :=
  ∃ y : Fin 63 → ℚ, (∀ i ∈ kept57 n j, RowPaid k n j i (y i)) ∧
    commonPrice k n * (Load.unitCap k * ∑ i ∈ kept57 n j, y i) ≤ q

theorem individual57.bound (lo : 29 ≤ n) (hi : n ≤ 73)
    {j : ℕ} {q : ℚ} (h : individual57 k n j q) :
    smallGap k n j ≤ q := by
  obtain ⟨y,r,t⟩ := h
  rw [smallGap_eq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by unfold commonPrice Load.common; positivity)) t
  rw [mul_sum]
  exact sum_le_sum fun i hi' => (r i hi').bound lo hi

def fee57 (k : Fin 3) (n j : ℕ) : ℚ :=
  (((RepairTotal.Dated.book k.val n)[j]?.getD 0 : ℕ) : ℚ) / 2^20

theorem before_of_lines
    (lines : ∀ k n, 29 ≤ n → n ≤ 73 → Active k n → ∀ j, j < 26 →
      individual57 k n j (fee57 k n j) ∨ pooled57 k n j (fee57 k n j)) :
    BeforePaid gapFee := by
  apply EarlyGap.paid
  apply gapFee_covered
  intro k n lo hi a j hj
  exact (lines k n lo hi a j hj).elim (individual57.bound lo hi) (pooled57.bound lo hi)

#print axioms before_of_lines
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
