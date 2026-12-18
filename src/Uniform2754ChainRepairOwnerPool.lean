import Uniform2754ChainRepairMarkPool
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


namespace RawGroups
theorem extend (v : Fin n → ℚ) (lo : ∀ i,1/2048  ≤  v i) (d b : ℕ) :
    orderedCost univ v d * SheetMass.freshCount (n-d) b  ≤  orderedCost univ v (d+b) := by
  have pos (i) : 0 ≤ v i := le_trans (by norm_num) (lo i)
  have hi : d ≤ d+b := by omega
  have g : ((n-d).choose b:ℚ) * subsetCost univ v d * (1/2048:ℚ)^b  ≤ 
      ((d+b).choose d:ℚ)*subsetCost univ v (d+b) := by
    have q := marginal d (d+b) v hi
    rw [Nat.add_sub_cancel_left] at q
    rw [←q,sum_mul];conv_rhs => rw [subsetCost,mul_sum]
    refine sum_le_sum fun T h => ?_
    obtain ⟨_,e⟩ := mem_powersetCard.mp h
    rw [subsetCost,sum_mul]
    calc
      _  ≤  ∑ _X∈T.powersetCard d, ∏ i∈T,v i := by
        refine sum_le_sum fun X x => ?_
        obtain ⟨s,r⟩ := mem_powersetCard.mp x
        have k : (T\X).card=b := by rw [card_sdiff_of_subset s,e,r,Nat.add_sub_cancel_left]
        rw [←prod_sdiff s,mul_comm (∏ i∈X,v i),←k,←prod_const]
        exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => by norm_num)
          (fun i _ => lo i)) (prod_nonneg (fun i _ => pos i))
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,e]
  have k := Nat.choose_mul_factorial_mul_factorial hi
  rw [Nat.add_sub_cancel_left] at k
  unfold orderedCost SheetMass.freshCount
  rw [Nat.descFactorial_eq_factorial_mul_choose,←k]
  push_cast
  refine le_trans (b:=((d.factorial:ℚ)*b.factorial)*((n-d).choose b * subsetCost univ v d * (1/2048:ℚ)^b))
    (le_of_eq (by ring)) ?_
  exact (mul_le_mul_of_nonneg_left g (by positivity :
    0 ≤ ((d.factorial:ℚ)*b.factorial))).trans (le_of_eq (by ring))

theorem unspent (xs : Demand n) : (unused xs).card=n-(code xs).degree := by
  have e : (names xs).toFinset=owners xs := by ext i;exact List.mem_toFinset.trans (nameMembership xs i)
  rw [unused,e,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  rfl

theorem collective (S : Finset (Demand n)) (u : Pattern) (eq : ∀ xs∈S,code xs=u)
    (v : Fin n → ℚ) (pos : ∀ i,0 ≤ v i) :
    (∑ xs∈S,∏ i∈owners xs,v i)  ≤  orderedCost univ v u.degree := by
  let total := (univ : Finset (Fin n)).powersetCard u.degree ×ˢ
    (univ : Finset (Equiv.Perm (Fin u.degree)))
  have enc (xs : Demand n) (h : xs∈S) := nameKeys xs (congrArg Pattern.degree (eq _ h))
  let pin := fun xs => (owners xs, if h : xs∈S then (enc xs h).choose else (1:Equiv.Perm (Fin u.degree)))
  have inj : Set.InjOn pin (S : Set (Demand n)) := by
    intro x hx y hy h
    have b := (eq x hx).trans (eq y hy).symm
    have q := congrArg (fun p : Finset (Fin n) × Equiv.Perm (Fin u.degree) => keys p.1 p.2) h
    change x∈S at hx
    change y∈S at hy
    simp only [pin,dif_pos hx,dif_pos hy,(enc x hx).choose_spec,(enc y hy).choose_spec] at q
    exact recover (congrArg Pattern.route b) (congrArg Pattern.order b) q
  have sub : S.image pin ⊆ total := by
    intro p h
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,congrArg Pattern.degree (eq x m)⟩,
      mem_univ _⟩
  calc
    _ = ∑ p∈S.image pin, ∏ i∈p.1,v i := by rw [sum_image inj]
    _  ≤  ∑ p∈total,∏ i∈p.1,v i := sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => prod_nonneg (fun i _ => pos i))
    _ = _ := by
      unfold total orderedCost subsetCost
      rw [sum_product,mul_sum]
      simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin]
#print axioms extend
#print axioms collective
end RawGroups
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

