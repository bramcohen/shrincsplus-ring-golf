import Alias29PinAllPick
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Paired Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 9300
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
def finalEight (w : Path) (a : H → Path) (R : Ranks H) (b : Column) (c : H → Column) :=
  let y := completePath w b
  let v := fun j => completePath (a j) (c j)
  (∀ i : Fin 8, Joined (paths v) (45-(36+i.val)) (36+i.val+1) (Sibling y (36+i.val)) ∨
      covered y v R (36+i.val)) ∧
    Guard (fun j => realize ((a j).site 44) (c j)) (realize (w.site 44) b)
def finalSpace (p : X → Path) (w : Path) (S : H → Finset X) (R : Ranks H) (b : Column) :=
  (Fintype.piFinset (fun j => S j ×ˢ (univ : Finset Column))).filter fun x =>
    finalEight w (fun j => p (x j).1) R b (fun j => (x j).2)
theorem allBill (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j)) (R : Ranks H) :
    ∃ A : Finset (Whole H), (∀ t ∈ A, t.possible w R g) ∧
    (∑ b, ((finalSpace p w S R b).card:ℚ)) ≤
      (∏ j, M j)*1020^(Fintype.card H+1)* ∑ t ∈ A, t.bill u g := by
  let B := fun b => finalSpace p w S R b
  have existsPlan (b : Column) (x : ↥(B b)) :
      ∃ t : Whole H, t.possible w R g ∧ x.val ∈ t.winning p w S b := by
    obtain ⟨v,q⟩ := mem_filter.mp x.property
    obtain ⟨l,e⟩ := visitRows q.1
    exact wholePick old (x:=x.val) (R:=R) (b:=b)
      (fun j => (mem_product.mp (Fintype.mem_piFinset.mp v j)).1) e q.2
  choose f hf using existsPlan
  let A := univ.biUnion fun b => univ.image (f b)
  have ok : ∀ t ∈ A, t.possible w R g := by
    intro t e
    obtain ⟨b,_,m⟩ := mem_biUnion.mp e
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact (hf b x).1
  refine ⟨A,ok,?_⟩
  have cover (b : Column) : ((B b).card:ℚ) ≤ ∑ t ∈ A, ((t.winning p w S b).card:ℚ) := by
    rw [←Nat.cast_sum]
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) (card_biUnion_le (s:=A) (t:=fun t => t.winning p w S b))
    intro x hx
    exact mem_biUnion.mpr ⟨f b ⟨x,hx⟩,mem_biUnion.mpr ⟨b,mem_univ _,
      mem_image_of_mem _ (mem_univ _)⟩,(hf b ⟨x,hx⟩).2⟩
  refine (sum_le_sum (fun b _ => cover b)).trans ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum (fun t ht => t.passBill hu hw old (ok t ht).1)
#print axioms allBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
