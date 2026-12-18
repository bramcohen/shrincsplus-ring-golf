import Alias29PinAllSeparate
import Alias29PinAllChoices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
abbrev Degree8 := ℕ × ℕ × ℕ
abbrev Series8 := AddMonoidAlgebra ℚ Degree8
def deg8 (z : Pick8) : Degree8 :=
  (if z.1=true ∧ z.2.1=.dark ∧ ¬ z.2.2=true then 1 else 0,
   if z.2.2=true ∧ (z.2.1.atSlot 7).live=true then 1 else 0,
   if z.2.2=true ∧ ¬ (z.2.1.atSlot 7).live=true then 1 else 0)
def fee8 (B : Finset (Fin 8)) (d : Degree8) :=
  if d.2.1+d.2.2 ≤ 4 then rate8 d.1 B * merged d.2.1 d.2.2 else 0
def total8 (B : Finset (Fin 8)) : Series8 →+ ℚ :=
  (Finsupp.liftAddHom (fun d : Degree8 => AddMonoidHom.mulLeft (fee8 B d))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
theorem single8 (B : Finset (Fin 8)) (d : Degree8) (q : ℚ) :
    total8 B (AddMonoidAlgebra.single d q) = fee8 B d*q := by
  change Finsupp.liftAddHom _ (Finsupp.single d q) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl
theorem faceCard8 (s : Finset H) (P : H → Prop) [DecidablePred P] :
    (univ.filter (fun j : ↥s => P j.val)).card =
    ∑ j : H, if j ∈ s ∧ P j then 1 else 0 := by
  simp only [←sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_bij (fun j _ => j.val)
  · intro j h
    exact mem_filter.mpr ⟨mem_univ _,j.property,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  intro j h
  exact ⟨⟨j,(mem_filter.mp h).2.1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩,rfl⟩

def dummy8 (k : Bundle8 H) : Whole H := Whole.mk k.2.1 (fun _ => none) k.2.2
theorem degreeEq8 (k : Bundle8 H) :
    (∑ j,deg8 (detail8 k j)) =
      ((spare k.1 k.2.1 k.2.2).card,heads (dummy8 k).faces,edges (dummy8 k).faces) := by
  apply Prod.ext
  · simp [Prod.fst_sum,deg8,detail8,spare]
    congr 1
    ext; simp
  apply Prod.ext
  · simpa only [Prod.fst_sum,Prod.snd_sum,deg8,detail8,decide_eq_true_eq] using!
      (faceCard8 k.2.2 (fun j => ((k.2.1 j).atSlot 7).live=true)).symm
  simpa only [Prod.snd_sum,deg8,detail8,decide_eq_true_eq] using!
    (faceCard8 k.2.2 (fun j => ¬((k.2.1 j).atSlot 7).live=true)).symm
#print axioms degreeEq8
def atom8 (g : Status) (B : Finset (Fin 8)) (x : Vector11) (z : Pick8) : Series8 :=
  AddMonoidAlgebra.single (deg8 z) (bits8 z.2.1 * (if z.1 then density g else 1) *
    avg (clean8 z.2.1 x B))
def series8 (g : Status) (B : Finset (Fin 8)) (x : Vector11) :=
  ∑ z ∈ choices8 g,atom8 g B x z
theorem prodAtom8 (g : H → Status) (B : Finset (Fin 8)) (x : Vector11) (k : Bundle8 H) :
    total8 B (∏ j,atom8 (g j) B x (detail8 k j)) =
      if k.2.2.card ≤ 4 then
        rate8 (spare k.1 k.2.1 k.2.2).card B *
        (∏ j,avg (clean8 (k.2.1 j) x B)) * tagPrice g k else 0 := by
  have h : heads (dummy8 k).faces + edges (dummy8 k).faces=k.2.2.card := by
    rw [heads,edges,card_filter_add_card_filter_not,card_univ,Fintype.card_coe]
    rfl
  unfold atom8
  have F (n : ℕ) : fee8 B (n,heads (dummy8 k).faces,edges (dummy8 k).faces) =
      if k.2.2.card ≤ 4 then rate8 n B * (dummy8 k).mergedFee else 0 := by
    change (if heads (dummy8 k).faces + edges (dummy8 k).faces ≤ 4 then rate8 n B * (dummy8 k).mergedFee else 0) = _
    rw [h]
  rw [AddMonoidAlgebra.prod_single,single8,degreeEq8,F]
  simp only [ detail8,decide_eq_true_eq,prod_mul_distrib,← prod_filter,filter_mem_eq_inter,
    univ_inter,tagPrice,Whole.raw,dummy8]
  by_cases he : k.2.2.card ≤ 4 <;> simp only [he,if_true,if_false] <;> ring
#print axioms prodAtom8
def slice8 (g : H → Status) (B : Finset (Fin 8)) (x : Vector11) :=
  total8 B (∏ j,series8 (g j) B x)
theorem sliceEq8 (g : H → Status) (B : Finset (Fin 8)) (x : Vector11) :
    slice8 g B x = ∑ k ∈ ledger8 g,rate8 (spare k.1 k.2.1 k.2.2).card B *
        (∏ j,avg (clean8 (k.2.1 j) x B)) * tagPrice g k := by
  unfold slice8 series8
  rw [prod_univ_sum,map_sum]
  let A := Fintype.piFinset (fun j => choices8 (g j))
  have e : ∀ f : H → Pick8, total8 B (∏ j,atom8 (g j) B x (f j)) =
      if (fold8 f).2.2.card ≤ 4 then
        rate8 (spare (fold8 f).1 (fold8 f).2.1 (fold8 f).2.2).card B *
        (∏ j,avg (clean8 ((fold8 f).2.1 j) x B)) * tagPrice g (fold8 f) else 0 :=
    fun f => by simpa only [detailFold] using prodAtom8 g B x (fold8 f)
  simp only [e,←sum_filter]
  refine sum_bij' (fun f _ => fold8 f) (fun k _ => detail8 k) ?_ ?_
    (fun f _ => detailFold f) (fun k _ => foldDetail k) (fun _ _ => rfl)
  · intro f h
    rw [ledgerEq,detailFold]
    exact mem_filter.mp h
  intro k h
  rw [mem_filter,foldDetail]
  exact (ledgerEq _ _).mp h
theorem collapse8 (g : H → Status) :
    endQuote g = ∑ B,avg (slice8 g B) := by
  rw [quoteEq8]
  simp only [show ∀ B, slice8 g B = _ from fun B => funext (sliceEq8 g B),sumAvg8]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [factor8,sum_mul,avgRight,avgTimes]
#print axioms collapse8
def rep8 : Fin 3 → Status
  | 0 => .centered
  | 1 => .pending
  | _ => .released 8 0 1 false
def group8 : Status → Fin 3
  | .centered => 0
  | .pending => 1
  | .released a i _ _ => if 4*a+i+1+11 ≤ 36 then 1 else 2
theorem repEq8 (g : Status) (B : Finset (Fin 8)) (x : Vector11) :
    series8 (rep8 (group8 g)) B x = series8 g B x := by
  have h : (rep8 (group8 g)).live=g.live ∧ density (rep8 (group8 g))=density g := by
    cases g with
    | centered | pending => exact ⟨rfl,rfl⟩
    | released a i rad m =>
      by_cases e : 4*a+i+1+11 ≤ 36 <;> simp [group8,e,rep8,density,endUnits,Status.live]
  have l : legal8 (rep8 (group8 g)) = legal8 g := by funext z; simp only [legal8,h.1]
  simp only [series8,choices8,atom8,l,h.2]
def count8 (g : H → Status) (i : Fin 3) := (univ.filter fun j => group8 (g j)=i).card
def reduced8 (c : Fin 3 → ℕ) :=
  ∑ B : Finset (Fin 8),avg fun x =>
    total8 B (∏ i,series8 (rep8 i) B x ^ c i)
theorem threeEq8 (g : H → Status) : endQuote g = reduced8 (count8 g) := by
  rw [collapse8,reduced8]
  apply sum_congr rfl
  intro B _
  apply congrArg avg
  funext x
  unfold slice8 count8
  congr 1
  rw [←prod_fiberwise_of_maps_to (f:=fun j => series8 (g j) B x)
    (show ∀ j ∈ univ,group8 (g j) ∈ univ from fun _ _ => mem_univ _)]
  apply prod_congr rfl
  intro i _
  rw [←prod_const]
  apply prod_congr rfl
  intro j hj
  rw [←(mem_filter.mp hj).2,repEq8]
#print axioms threeEq8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
