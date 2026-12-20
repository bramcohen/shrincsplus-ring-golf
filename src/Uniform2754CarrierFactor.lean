import Uniform2754CarrierStripBound

/-! Factor the finite physical bound by deficiency mask. Each side keeps its
own coefficient as part of the key, so this step needs no invariance under
relabeling. The sums retain the ordered run words and the split stamp sizes. -/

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

abbrev Mask := List (Fin 4)
abbrev RankKey := List Run × List Run × ℚ
abbrev SlotKey := List Hybrid.Sketch × Sizes × ℚ

def rankKey (t : Colors.Strip) : RankKey := (t.centers,t.fresh,t.w.rank)
def slotKey (t : Colors.Strip) : SlotKey := (t.layout,t.sizes,t.w.marker)
def rankFee (σ : CarrierAccept.Shape) (a : RankKey) := a.2.2 / (σ.2.1.factorial : ℚ)
def slotFee (b : SlotKey) := b.2.2 / (perm b.2.1 : ℚ)

theorem fee_eq (t : Colors.Strip) (h : shapeOf t.block = σ) :
    CarrierAccept.massOf t.block = rankFee σ (rankKey t) * slotFee (slotKey t) := by
  subst σ
  simp only [CarrierAccept.massOf,Strip.block,Strip.scale,rankFee,slotFee,rankKey,slotKey,shapeOf]
  ring

theorem key_inj {t u : Colors.Strip} (ht : shapeOf t.block = σ) (hu : shapeOf u.block = σ)
    (mask : t.mask = u.mask) (r : rankKey t = rankKey u) (l : slotKey t = slotKey u) : t = u := by
  have h := ht.trans hu.symm
  rcases t with ⟨_,_,_,_,_,⟨⟩⟩
  rcases u with ⟨_,_,_,_,_,⟨⟩⟩
  simp only [shapeOf,Strip.block,rankKey,slotKey,Prod.mk.injEq] at h mask r l
  grind

def fiber (S : Finset Colors.Strip) (m : Mask) := S.filter fun t => t.mask=m

def factored (S : Finset Colors.Strip) (σ : CarrierAccept.Shape) (m : Mask) :=
  (∑ a ∈ (fiber S m).image rankKey, rankFee σ a) *
  (∑ b ∈ (fiber S m).image slotKey, slotFee b)

theorem fiber_le (S : Finset Colors.Strip) (m : Mask)
    (ok : ∀ t ∈ S, shapeOf t.block = σ ∧ t.w.valid) :
    (∑ t ∈ fiber S m, CarrierAccept.massOf t.block) ≤ factored S σ m := by
  let F := fiber S m
  let key := fun t : Colors.Strip => (rankKey t, slotKey t)
  let fee := fun k : RankKey × SlotKey => rankFee σ k.1 * slotFee k.2
  have spec {t} (ht : t ∈ F) := ok t (mem_filter.mp ht).1
  have inj : Set.InjOn key ↑F := by
    intro t ht u hu e
    exact key_inj (spec ht).1 (spec hu).1
      ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)
      (congrArg Prod.fst e) (congrArg Prod.snd e)
  calc
    _ = ∑ k ∈ F.image key, fee k := by
      rw [sum_image inj]
      exact sum_congr rfl fun t ht => fee_eq t (spec ht).1
    _ ≤ ∑ k ∈ F.image rankKey ×ˢ F.image slotKey, fee k := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
        exact mem_product.mpr ⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht⟩
      · rintro ⟨a,b⟩ hk _
        obtain ⟨ha,hb⟩ := mem_product.mp hk
        obtain ⟨t,ht,et⟩ := mem_image.mp ha
        obtain ⟨u,hu,eu⟩ := mem_image.mp hb
        change rankKey t = a at et
        change slotKey u = b at eu
        subst a b
        exact mul_nonneg (div_nonneg (spec ht).2.2.2.2.1 (by positivity))
          (div_nonneg (spec hu).2.2.2.2.2 (by positivity))
    _ = factored S σ m := by
      rw [sum_product,factored,sum_mul]
      simp only [fee,F,mul_sum]

theorem strip_spec {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) :
    shapeOf t.block = σ ∧ t.w.valid ∧ t.mask ∈ masks := by
  obtain ⟨b,⟨av,_,sh⟩,rfl⟩ := mem_strips.mp ht
  refine ⟨sh,(chartLaw av).1,?_⟩
  obtain ⟨u,_,valid,rfl⟩ := av
  obtain ⟨j,_,y,e⟩ := valid.2.2.2.2
  change u.mask ∈ masks
  rw [e]
  exact List.mem_toFinset.mpr (List.mem_sublists.mpr List.filter_sublist)

theorem total_le (g q f d : ℕ) (M : Policies) (p : Census) (σ : CarrierAccept.Shape)
    (z : Lanes n) :
    total g q f d M p σ z ≤ ∑ m ∈ masks, factored (strips g q f d M z p σ) σ m := by
  unfold total
  rw [← sum_fiberwise_of_maps_to (show ∀ t ∈ strips g q f d M z p σ, t.mask ∈ masks from
    fun _ ht => (strip_spec ht).2.2)]
  exact sum_le_sum fun m _ => fiber_le _ m fun _ ht => ⟨(strip_spec ht).1,(strip_spec ht).2.1⟩

/-- A comparison for each of the 16 masks suffices, uniformly over source labelings. -/
theorem grouped_bound (n g q f d : ℕ) (M : Policies)
    (C : Census → CarrierAccept.Shape → Mask → ℚ)
    (check : ∀ (z : Lanes n) p σ m, m ∈ masks →
      factored (strips g q f d M z p σ) σ m ≤ C p σ m) :
    BinBound (n:=n) g q f d M (fun p σ => ∑ m ∈ masks, C p σ m) := by
  intro z p σ V ok inj
  refine (weight_bound n g q f d M z p σ V ok inj).trans ?_
  refine sup'_le (lanes_ne n) _ (fun y _ => ?_)
  exact (total_le g q f d M p σ y).trans (sum_le_sum (check y p σ))

#print axioms grouped_bound
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
