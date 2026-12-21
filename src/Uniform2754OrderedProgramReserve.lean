import Uniform2754OrderedProgram

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000


variable (proj : Selector) (dropped : Omission)


def band (p : ℕ) := if p = 0 then fineDest else HighSource.dest
def firstDay (p : ℕ) : ℕ := if p = 0 then 26 else 32
def stopDay (p : ℕ) : ℕ := if p = 0 then 32 else 36

def term (p : ℕ) (k : Fin 3) (i : ℕ) :=
  if AtBy (band p) k i then weightBy (band p) k i *
    extraPart proj dropped k i (firstDay p) (stopDay p) else 0

theorem entry (p : ℕ) (k : Fin 3) (i : ℕ) :
    bill proj (p,k.val,i+1) (exceptions dropped) = term proj dropped p k i * 2^20 := by
  have w : width (p,k.val,i+1) = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have days : (if p = 0 then Ico 26 32 else Ico 32 36 : Finset ℕ) =
      Ico (firstDay p) (stopDay p) := by unfold firstDay stopDay; split <;> rfl
  unfold bill rows term extraPart
  dsimp only
  rw [w,days,sum_filter,sum_product]
  simp only [Nat.add_sub_cancel]
  rw [ite_mul,zero_mul]
  by_cases he : AtBy (band p) k i
  · rw [if_pos he,mul_sum,sum_mul]
    apply sum_congr rfl
    intro j hj
    have h := mem_Ico.mp hj
    have wh : Link.cellWeight k i j = weightBy (band p) k i := by
      unfold firstDay stopDay at h
      unfold Link.cellWeight band
      by_cases h0 : p = 0 <;> simp [h0] at h ⊢ <;> omega
    rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro m _
    unfold extra
    rw [wh,Nat.add_sub_cancel]
    split <;> simp
  rw [if_neg he]
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro m _
  refine if_neg ?_
  intro h
  have u := mem_Ico.mp hj
  unfold firstDay stopDay at u
  unfold band at he
  rcases h.1.1 with ⟨h,_,_⟩ | ⟨h,_,_⟩ <;>
    by_cases hp : p = 0 <;> simp [hp] at he u <;> first | exact he h | omega

theorem supported (p : ℕ) (k : Fin 3) (i : ℕ) (h : AtBy (band p) k i) :
    29 ≤ i+1 ∧ i+1 ≤ 77 := by
  obtain ⟨q,hq,act,rfl⟩ := h
  have bounds := activeSmall act
  unfold band
  split
  · unfold fineDest fineEnd
    split_ifs <;> omega
  have hcheck : ∀ a : Fin 3, ∀ b ∈ Icc 29 73, Active a b →
      29 ≤ HighSource.dest a b+1 ∧ HighSource.dest a b+1 ≤ 77 := by decide +kernel
  exact hcheck k _ (mem_Icc.mpr bounds) act

theorem reindex (p : ℕ) (k : Fin 3) :
    (∑ i ∈ range 98, term proj dropped p k i) * 2^20 =
      ∑ n ∈ Icc 29 77, bill proj (p,k.val,n) (exceptions dropped) := by
  rw [sum_mul]
  let S := (range 98).filter fun i => i+1 ∈ Icc 29 77
  trans ∑ i ∈ S, term proj dropped p k i * 2^20
  · symm
    apply sum_subset (filter_subset _ _)
    intro i hi hoff
    have off : ¬ AtBy (band p) k i :=
      fun h => hoff (mem_filter.mpr ⟨hi,mem_Icc.mpr (supported p k i h)⟩)
    rw [term,if_neg off,zero_mul]
  refine sum_bij (fun i _ => i+1) (fun i hi => (mem_filter.mp hi).2)
    (fun _ _ _ _ h => Nat.succ.inj h) ?_ (fun i _ => (entry proj dropped p k i).symm)
  intro n hn
  have h := mem_Icc.mp hn
  refine ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),mem_Icc.mpr (by omega)⟩,by omega⟩

theorem overWidth (p : ℕ) :
    (∑ k : Fin 3, ∑ i ∈ range 98, term proj dropped p k i) * 2^20 =
      ∑ z ∈ (Icc 0 2) ×ˢ (Icc 29 77), bill proj (p,z) (exceptions dropped) := by
  rw [sum_mul,sum_product]
  refine sum_bij (fun k _ => k.val) (fun k _ => mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩)
    (fun _ _ _ _ h => Fin.ext h) ?_ (fun k _ => reindex proj dropped p k)
  intro i hi
  have h := mem_Icc.mp hi
  exact ⟨⟨i,by omega⟩,mem_univ _,rfl⟩

theorem totalIncrease :
    increase proj dropped * 2^20 =
      ∑ x ∈ EndTable.reserveCells, bill proj x (exceptions dropped) := by
  unfold EndTable.reserveCells
  rw [sum_product,show Icc 0 1 = ({0,1} : Finset ℕ) by decide,
    sum_insert (by decide),sum_singleton,← overWidth,← overWidth,← add_mul]
  unfold increase
  simp only [sum_add_distrib]
  rfl

theorem budget (hp : PhysicalBound proj) (hs : SkipBound proj dropped) :
    increase proj dropped * 2^20 + (∑ x ∈ EndTable.reserveCells, ticks x 2) ≤ 1886773 := by
  rw [totalIncrease,← sum_add_distrib]
  exact total proj dropped hp hs

theorem program_budget (G : Fin 3 → ℕ → ℕ) (p pF : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ) (hp : PhysicalBound proj) (hs : SkipBound proj dropped) :
    programFine G (augmented proj dropped p) (augmented proj dropped pF) last lastF +
        (∑ x ∈ EndTable.reserveCells, ticks x 2) / 2^20 ≤
      programFine G p pF last lastF + 1886773 / 2^20 := by
  rw [program_eq,add_assoc]
  refine add_le_add le_rfl ?_
  have h := budget proj dropped hp hs
  linarith only [h]

#print axioms budget
#print axioms program_budget

#print axioms entry
#print axioms reindex
end
end Uniform2754.PriceBridge.OrderedReserve
