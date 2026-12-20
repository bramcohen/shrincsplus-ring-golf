import Uniform2754CarrierFinite

/-! The physical strip bound for a fixed policy. A strip includes both ordered
run words. We take its image once per source labeling, then maximize over
labelings only after summing. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept

variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

def stripOf (g d : ℕ) (z : Lanes n) (b : Bin n) := (anon z (chart g d b)).strip

def strips (g q f d : ℕ) (M : Policies) (z : Lanes n) (p : Census) (σ : CarrierAccept.Shape) :=
  ((bins n g q f d M).filter fun b =>
    b.available g q f d M z ∧ b.P=p ∧ shapeOf (binBlock g d b)=σ).image (stripOf g d z)

theorem mem_strips {t : Colors.Strip} : t ∈ strips g q f d M z p σ ↔
    ∃ b : Bin n, (b.available g q f d M z ∧ b.P=p ∧ shapeOf (binBlock g d b)=σ) ∧
      stripOf g d z b=t := by
  constructor
  · intro h
    obtain ⟨b,hb,e⟩ := mem_image.mp h
    exact ⟨b,(mem_filter.mp hb).2,e⟩
  · rintro ⟨b,hb,rfl⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨bin_mem hb.1,hb⟩)

theorem mass_nn {t : Colors.Strip} (h : t ∈ strips g q f d M z p σ) :
    0 ≤ CarrierAccept.massOf t.block := by
  obtain ⟨b,hb,rfl⟩ := mem_strips.mp h
  have v : (stripOf g d z b).w.valid := (chartLaw hb.1).1
  have w := blockValid v
  exact mul_nonneg w.2.2.2.1 w.2.2.2.2

def total (g q f d : ℕ) (M : Policies) (p : Census) (σ : CarrierAccept.Shape) (z : Lanes n) :=
  ∑ t ∈ strips g q f d M z p σ, CarrierAccept.massOf t.block

theorem lanes_ne (n : ℕ) : (lanes n).Nonempty := ⟨fun _ => .none,lane_mem _⟩

def weight (n g q f d : ℕ) (M : Policies) (p : Census) (σ : CarrierAccept.Shape) :=
  (lanes n).sup' (lanes_ne n) (total g q f d M p σ)

theorem weight_bound (n g q f d : ℕ) (M : Policies) :
    BinBound (n:=n) g q f d M (weight n g q f d M) := by
  intro z p σ V ok inj
  calc
    _ = ∑ t ∈ V.image (stripOf g d z), CarrierAccept.massOf t.block := by
      rw [sum_image (show Set.InjOn (stripOf g d z) ↑V from inj)]
      rfl
    _ ≤ total g q f d M p σ z := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun t ht _ => mass_nn ht)
      intro t ht
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
      exact mem_strips.mpr ⟨b,ok b hb,rfl⟩
    _ ≤ weight n g q f d M p σ := le_sup' (total g q f d M p σ) (lane_mem z)

/-- Every finite image has a subset of representatives with the same image. -/
private theorem representatives {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (φ : α → β) (T : Finset β) (h : T ⊆ S.image φ) :
    ∃ V ⊆ S, Set.InjOn φ ↑V ∧ V.image φ = T := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | @insert y T hy ih =>
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (h (mem_insert_self y T))
    obtain ⟨V,sub,inj,eq⟩ := ih (fun _ m => h (mem_insert_of_mem m))
    have diff (v) (hv : v ∈ V) : φ v ≠ φ x := fun e =>
      hy (eq ▸ mem_image.mpr ⟨v,hv,e⟩)
    refine ⟨insert x V,insert_subset hx sub,?_,by rw [image_insert,eq]⟩
    intro a ha b hb e
    rcases mem_insert.mp ha with rfl|haV <;> rcases mem_insert.mp hb with rfl|hbV
    · rfl
    · exact (diff _ hbV e.symm).elim
    · exact (diff _ haV e).elim
    · exact inj haV hbV e

/-- No smaller table can satisfy the physical condition at the same policy. -/
theorem weight_le {B : Census → CarrierAccept.Shape → ℚ}
    (bound : BinBound (n:=n) g q f d M B) (p : Census) (σ : CarrierAccept.Shape) :
    weight n g q f d M p σ ≤ B p σ := by
  refine sup'_le (lanes_ne n) _ (fun z _ => ?_)
  let S := (bins n g q f d M).filter fun b =>
    b.available g q f d M z ∧ b.P=p ∧ shapeOf (binBlock g d b)=σ
  obtain ⟨V,sub,inj,eq⟩ := representatives S (stripOf g d z) (strips g q f d M z p σ)
    (Subset.refl _)
  unfold total
  rw [← eq,sum_image inj]
  exact bound z p σ V (fun b hb => (mem_filter.mp (sub hb)).2) inj

#print axioms weight_bound
#print axioms weight_le
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
