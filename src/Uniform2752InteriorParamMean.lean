import Uniform2752InteriorParamTranslate

/-! The strict count is the exact mean after projecting away unused columns. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Sites PhysicalRanks Law Contacts.GuardMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
variable {c h q : ℕ}

def testPrice (o : Fin h → Fin 6) (t : Column)
    (v : Fin c → Column) (w : Fin h → Column) : ℚ :=
  (score (outerMask t) (orTuple (centerMask t) v) (List.ofFn (fun i => (o i,w i))) : ℚ)

theorem meanPrice (o : Fin h → Fin 6) (c : ℕ) :
    avg (fun t : Column => avg (fun vw : (Fin c → Column) × (Fin h → Column) =>
      testPrice o t vw.1 vw.2)) = (orderedCount c o : ℚ) / 1020^(1+c+h) := by
  let f := fun p : Column × (Fin c → Column) × (Fin h → Column) =>
    testPrice o p.1 p.2.1 p.2.2
  refine (avg_prod f).symm.trans ?_
  unfold avg orderedCount
  simp only [f,testPrice,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,cardColumn,Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,Nat.cast_ofNat]
  rw [pow_add,pow_add,pow_one,mul_assoc]

theorem restrictPrice (o : Fin h → Fin 6) (f : Fin c ⊕ Fin h → Fin q)
    (inj : Function.Injective f) (t : Column) :
    avg (fun w : Fin q → Column => testPrice o t
      (fun i => w (f (.inl i))) (fun j => w (f (.inr j)))) =
    avg (fun vw : (Fin c → Column) × (Fin h → Column) => testPrice o t vw.1 vw.2) := by
  let e : ((Fin c ⊕ Fin h) → Column) ≃ (Fin c → Column) × (Fin h → Column) :=
    Equiv.sumArrowEquivProdArrow _ _ _
  let p := fun vw : (Fin c → Column) × (Fin h → Column) => testPrice o t vw.1 vw.2
  exact (avg_restrict f inj (fun v => p (e v))).trans (avg_transport e p)

theorem projectedCost (g : ℚ) (o : Fin h → Fin 6) (size : h < 5)
    (f : Fin c ⊕ Fin h → Fin q) (inj : Function.Injective f) :
    avg (fun t : Column => avg (fun w : Fin q → Column => testPrice o t
      (fun i => w (f (.inl i))) (fun j => w (f (.inr j))))) *
        (g^h / ((h.factorial : ℚ) * 2048^h)) * 2^200 =
      guardCost g c ⟨⟨h,size⟩,o⟩ := by
  simp_rw [restrictPrice o f inj]
  rw [meanPrice]
  change _ = (orderedCount c o : ℚ) * (g^h / (1020^(1+c+h) * (h.factorial : ℚ) * 2048^h)) * 2^200
  rw [mul_assoc (1020^(1+c+h) : ℚ),div_mul_div_comm,mul_div_assoc]

variable {k : Fin 3} {S : Source k q} {x : Desc k q} {a : Bucket q} {r : Ticket}

theorem Source.labels (nz : S.family.mass x a r ≠ 0) :
    Function.Injective (Sum.elim (centersAt k a r 44).toList.get x.guardPerm.2.1) := by
  obtain ⟨g,paid⟩ := Source.paidOrder nz
  have valid := (guardMin_card _ _ (C := (centersAt k a r 44).toList) g).1
  have dis : ∀ i j, (centersAt k a r 44).toList.get i ≠ x.guardPerm.2.1 j := by
    intro i j eq
    unfold orderMass at paid
    split at paid
    · rename_i ok
      exact (mem_filter.mp valid).2.1 _ (ok.2 j) (by rw [← eq]; exact List.get_mem _ i)
    · exact paid rfl
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl ((List.nodup_iff_injective_get.mp (nodup_toList (centersAt k a r 44))) eq)
  · exact (dis i j eq).elim
  · exact (dis j i eq.symm).elim
  · exact congrArg Sum.inr (x.guardPerm.2.2 eq)

#print axioms meanPrice
#print axioms restrictPrice
#print axioms projectedCost
#print axioms Source.labels
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
