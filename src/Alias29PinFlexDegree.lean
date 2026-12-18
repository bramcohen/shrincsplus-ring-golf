import Alias29PinFlexPay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
def atom8 (P : Bool → ℚ) (B : Finset (Fin 8)) (x : Vector11) (z : Pick8) : Series8 :=
  AddMonoidAlgebra.single (deg8 z) (bits8 z.2.1 * P z.1 *
    avg (clean8 z.2.1 x B))
def series8 (P : Bool → ℚ) (g : Status) (B : Finset (Fin 8)) (x : Vector11) :=
  ∑ z ∈ choices8 g,atom8 P B x z
theorem prodAtom8 (W : H → Bool → ℚ) (B : Finset (Fin 8)) (x : Vector11) (k : Bundle8 H) :
    total8 B (∏ j,atom8 (W j) B x (detail8 k j)) =
      if k.2.2.card ≤ 4 then
        rate8 (spare k.1 k.2.1 k.2.2).card B *
        (∏ j,avg (clean8 (k.2.1 j) x B)) * pay W k else 0 := by
  have h : heads (dummy8 k).faces + edges (dummy8 k).faces=k.2.2.card := by
    rw [heads,edges,card_filter_add_card_filter_not,card_univ,Fintype.card_coe]
    rfl
  unfold atom8
  have F (n : ℕ) : fee8 B (n,heads (dummy8 k).faces,edges (dummy8 k).faces) =
      if k.2.2.card ≤ 4 then rate8 n B * (dummy8 k).mergedFee else 0 := by
    change (if heads (dummy8 k).faces + edges (dummy8 k).faces ≤ 4 then rate8 n B * (dummy8 k).mergedFee else 0) = _
    rw [h]
  rw [AddMonoidAlgebra.prod_single,single8,degreeEq8,F]
  simp only [ detail8,decide_eq_true_eq,prod_mul_distrib,pay,Whole.raw,dummy8]
  by_cases he : k.2.2.card ≤ 4 <;> simp only [he,if_true,if_false] <;> ring
#print axioms prodAtom8
def slice8 (W : H → Bool → ℚ) (g : H → Status) (B : Finset (Fin 8)) (x : Vector11) :=
  total8 B (∏ j,series8 (W j) (g j) B x)
theorem sliceEq8 (W : H → Bool → ℚ) (g : H → Status) (B : Finset (Fin 8)) (x : Vector11) :
    slice8 W g B x = ∑ k ∈ ledger8 g,rate8 (spare k.1 k.2.1 k.2.2).card B *
        (∏ j,avg (clean8 (k.2.1 j) x B)) * pay W k := by
  unfold slice8 series8
  rw [prod_univ_sum,map_sum]
  let A := Fintype.piFinset (fun j => choices8 (g j))
  have e : ∀ f : H → Pick8, total8 B (∏ j,atom8 (W j) B x (f j)) =
      if (fold8 f).2.2.card ≤ 4 then
        rate8 (spare (fold8 f).1 (fold8 f).2.1 (fold8 f).2.2).card B *
        (∏ j,avg (clean8 ((fold8 f).2.1 j) x B)) * pay W (fold8 f) else 0 :=
    fun f => by simpa only [detailFold] using prodAtom8 W B x (fold8 f)
  simp only [e,←sum_filter]
  refine sum_bij' (fun f _ => fold8 f) (fun k _ => detail8 k) ?_ ?_
    (fun f _ => detailFold f) (fun k _ => foldDetail k) (fun _ _ => rfl)
  · intro f h
    rw [ledgerEq,detailFold]
    exact mem_filter.mp h
  intro k h
  rw [mem_filter,foldDetail]
  exact (ledgerEq _ _).mp h
theorem collapse8 (W : H → Bool → ℚ) (g : H → Status) :
    meanPay W g = ∑ B,avg (slice8 W g B) := by
  rw [payEq]
  simp only [show ∀ B, slice8 W g B = _ from fun B => funext (sliceEq8 W g B),sumAvg8]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [factor8,sum_mul,avgRight,avgTimes]
#print axioms collapse8

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
