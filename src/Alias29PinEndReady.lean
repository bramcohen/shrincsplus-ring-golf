import Alias29PinEndSimple
import Alias29PinEndMature
import Alias29PinEndWitness
import Alias29PinEndPaid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover Paired Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9600
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status} {R : Ranks H}
def windowOK (w : Path) (a : H → Path) (R : Ranks H) (b : Column) (c : H → Column) :=
  let y := completePath w b
  let v := fun j => completePath (a j) (c j)
  (∀ i : Fin 8, Joined (paths v) (45-(36+i.val)) (36+i.val+1) (Sibling y (36+i.val)) ∨
      covered y v R (36+i.val)) ∧
    ∃ h, GuardT (realize ((a h).site 44) (c h)) (realize (w.site 44) b)
def menu8 (w : Path) (R : Ranks H) (g : H → Status) (t : EndPlan H) :=
  t.fits g ∧ (((t.run t.guard).atSlot 7).live=true ∨ t.run t.guard=.dark) ∧
  ∃ (l : Rows H) (f : Slot l ↪ H), pattern l ∈ layouts (counts l) ∧
    (∀ i, counts l i=0 ↔ paid8 t.run R i) ∧ t.marks=labels f (stamped w l) ∧
    ∑ i, counts l i ≤ Fintype.card H
theorem eligible (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    {x : H → X × Column} (sub : ∀ j, (x j).1 ∈ S j)
    {b : Column} (ok : windowOK w (fun j => p (x j).1) R b (fun j => (x j).2)) :
    ∃ t, menu8 w R g t ∧ x ∈ t.box p w S b := by
  choose r runs using fun j => classify8 (p (x j).1) w
  obtain ⟨l,e⟩ := visitRows ok.1
  obtain ⟨h,q⟩ := ok.2
  obtain ⟨v,m,s⟩ := endWitness old sub runs (h:=h) (b:=b) q e
  exact ⟨_,⟨v,s,l,indexed l e.keys,e.layout.1,paidLayout runs e,rfl,e.bound⟩,m⟩
def windowSet (p : X → Path) (w : Path) (S : H → Finset X) (R : Ranks H) (b : Column) :=
  (Fintype.piFinset (fun j => S j ×ˢ (univ : Finset Column))).filter fun x =>
    windowOK w (fun j => p (x j).1) R b (fun j => (x j).2)
theorem windowCost (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    (A : Finset (EndPlan H)) (ha : ∀ t, t ∈ A ↔ menu8 w R g t) :
    (∑ b, ((windowSet p w S R b).card:ℚ)) ≤
      (∏ j, M j) * ∑ t ∈ A, t.fee u g := by
  refine sumEnd hu hw old A id (fun t ht => ((ha t).mp ht).1) _ ?_
  intro b x hx
  obtain ⟨v,q⟩ := mem_filter.mp hx
  obtain ⟨t,y,z⟩ := eligible old (x:=x) (R:=R) (b:=b)
    (fun j => (mem_product.mp (Fintype.mem_piFinset.mp v j)).1) q
  exact ⟨t,(ha t).mpr y,z⟩
#print axioms windowCost
end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status} {R : Ranks H}
def readyMenu (w : Path) (R : Ranks H) (g : H → Status) (t : EndPlan H) :=
  menu8 w R g t ∧ ∀ j, mature (g j) (t.run j) (t.marks j)
theorem eligibleAge (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    {x : H → X × Column} (sub : ∀ j, (x j).1 ∈ S j)
    {b : Column} (ok : windowOK w (fun j => p (x j).1) R b (fun j => (x j).2)) :
    ∃ t, readyMenu w R g t ∧ x ∈ t.box p w S b := by
  choose r runs using fun j => classify8 (p (x j).1) w
  obtain ⟨l,e⟩ := visitRows ok.1
  obtain ⟨h,q⟩ := ok.2
  obtain ⟨v,m,s⟩ := endWitness old sub runs (h:=h) (b:=b) q e
  refine ⟨_,⟨⟨v,s,l,indexed l e.keys,e.layout.1,paidLayout runs e,rfl,e.bound⟩,?_⟩,m⟩
  intro j
  refine ⟨endAge (old j) (sub j) (runs j),?_⟩
  intro z hz
  let f := indexed l e.keys
  change labels f (stamped w l) j=some z at hz
  by_cases d : ∃ i, f i=j
  · obtain ⟨i,rfl⟩ := d
    rw [labels,f.injective.extend_apply] at hz
    rw [←Option.some.inj hz]
    exact markAge e i (old _) (sub (f i)) rfl
  rw [labels,Function.extend_apply' _ _ _ d] at hz
  contradiction
theorem finiteAgeBill (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j)) (R : Ranks H) :
    ∃ A : Finset (EndPlan H), (∀ t ∈ A, readyMenu w R g t) ∧
    (∑ b, ((windowSet p w S R b).card:ℚ)) ≤ (∏ j, M j) * ∑ t ∈ A, t.fee u g := by
  let B := fun b => windowSet p w S R b
  have existsPlan (b : Column) (x : ↥(B b)) :
      ∃ t, readyMenu w R g t ∧ x.val ∈ t.box p w S b := by
    obtain ⟨v,q⟩ := mem_filter.mp x.property
    exact eligibleAge old (x:=x.val) (R:=R) (b:=b)
      (fun j => (mem_product.mp (Fintype.mem_piFinset.mp v j)).1) q
  choose f hf using existsPlan
  let A := univ.biUnion fun b => univ.image (f b)
  have ok : ∀ t ∈ A, readyMenu w R g t := by
    intro t e
    obtain ⟨b,_,m⟩ := mem_biUnion.mp e
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact (hf b x).1
  refine ⟨A,ok,sumEnd hu hw old A id (fun t ht => (ok t ht).1.1) B ?_⟩
  intro b x hx
  exact ⟨f b ⟨x,hx⟩,mem_biUnion.mpr ⟨b,mem_univ _,mem_image_of_mem _ (mem_univ _)⟩,
    (hf b ⟨x,hx⟩).2⟩
#print axioms finiteAgeBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
