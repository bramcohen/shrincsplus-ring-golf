import Uniform2754CarrierRankWords
import Uniform2754CarrierSlotWords

/-! Independent rank and slot certificates. Each support is a set of unweighted
words. There is no need to include the rational fee in either index. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

abbrev RankWord := List Run × List Run
abbrev SlotWord := List Hybrid.Sketch × Sizes
def runs (a : RankKey) : RankWord := (a.1,a.2.1)
def slots (a : SlotKey) : SlotWord := (a.1,a.2.1)

theorem runs_inj (m : Mask) :
    Set.InjOn runs ↑((fiber (strips g q f d M z p σ) m).image rankKey) := by
  intro a ha b hb e
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
  obtain ⟨ht,mt⟩ := mem_filter.mp ht
  obtain ⟨hu,mu⟩ := mem_filter.mp hu
  have h := rank_eq ht hu (congrArg Prod.fst e) (congrArg Prod.snd e) (mt.trans mu.symm)
  simp only [runs,rankKey,Prod.mk.injEq] at e ⊢
  exact ⟨e.1,e.2,h⟩

theorem slots_inj (m : Mask) :
    Set.InjOn slots ↑((fiber (strips g q f d M z p σ) m).image slotKey) := by
  intro a ha b hb e
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
  obtain ⟨ht,mt⟩ := mem_filter.mp ht
  obtain ⟨hu,mu⟩ := mem_filter.mp hu
  have h := marker_eq ht hu (mt.trans mu.symm) (congrArg Prod.fst e) (congrArg Prod.snd e)
  simp only [slots,slotKey,Prod.mk.injEq] at e ⊢
  exact ⟨e.1,e.2,h⟩

structure Polynomial (α : Type) where
  support : Finset α
  coeff : α → ℚ
  nn : ∀ i ∈ support, 0 ≤ coeff i

variable {α β : Type}

def Polynomial.value (P : Polynomial α) := ∑ i ∈ P.support, P.coeff i

theorem Polynomial.bound [DecidableEq α] (P : Polynomial α) (S : Finset β) (key : β → α)
    (fee : β → ℚ) (inj : Set.InjOn key ↑S)
    (h : ∀ a ∈ S, key a ∈ P.support ∧ fee a ≤ P.coeff (key a)) :
    (∑ a ∈ S, fee a) ≤ P.value := by
  refine (sum_le_sum (s:=S) (g:=fun a => P.coeff (key a)) (fun a ha => (h a ha).2)).trans ?_
  rw [← sum_image inj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => P.nn i hi)
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact (h a ha).1

/-- Per-word comparisons imply the grouped table bound. Each rank coefficient
includes the fresh factorial, each slot coefficient the stamp factorials. -/
theorem polynomial_bound (n g q f d : ℕ) (M : Policies)
    (R : CarrierAccept.Shape → Mask → Polynomial RankWord)
    (L : Census → CarrierAccept.Shape → Mask → Polynomial SlotWord)
    (hr : ∀ (z : Lanes n) p σ t, t ∈ strips g q f d M z p σ →
      runs (rankKey t) ∈ (R σ t.mask).support ∧
      rankFee σ (rankKey t) ≤ (R σ t.mask).coeff (runs (rankKey t)))
    (hl : ∀ (z : Lanes n) p σ t, t ∈ strips g q f d M z p σ →
      slots (slotKey t) ∈ (L p σ t.mask).support ∧
      slotFee (slotKey t) ≤ (L p σ t.mask).coeff (slots (slotKey t))) :
    BinBound (n:=n) g q f d M
      (fun p σ => ∑ m ∈ masks, (R σ m).value * (L p σ m).value) := by
  apply grouped_bound n g q f d M (fun p σ m => (R σ m).value * (L p σ m).value)
  intro z p σ m _
  unfold factored
  refine mul_le_mul ((R σ m).bound _ runs _ (runs_inj m) ?_)
    ((L p σ m).bound _ slots _ (slots_inj m) ?_) ?_ ?_
  · intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨h,e⟩ := mem_filter.mp ht
    rw [← e]
    exact hr z p σ t h
  · intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨h,e⟩ := mem_filter.mp ht
    rw [← e]
    exact hl z p σ t h
  · refine sum_nonneg fun a ha => ?_
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    have v := (strip_spec (mem_filter.mp ht).1).2.1
    exact div_nonneg v.2.2.2.2 (by positivity)
  · exact sum_nonneg (R σ m).nn

#print axioms polynomial_bound
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
