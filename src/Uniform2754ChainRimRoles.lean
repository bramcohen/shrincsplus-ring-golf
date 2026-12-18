import Uniform2754ChainRimPanel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

def visits (A : Chart) (v : A.D ↪ H) (j : H) :=
  (Fintype.piFinset A.menu).image fun t => writeAt v t j

omit [Fintype H] in
theorem visitsNone (A : Chart) (v : A.D ↪ H) (j : H)
    (ok : (Fintype.piFinset A.menu).Nonempty) (away : j ∉ univ.image v) :
    visits A v j = {none} := by
  ext a
  obtain ⟨x,hx⟩ := ok
  simp only [visits,mem_image,remote v _ j away,mem_singleton]
  constructor
  · rintro ⟨t,_,h⟩
    exact h.symm
  rintro rfl
  exact ⟨x,hx,rfl⟩

omit [Fintype H] [DecidableEq H] in
theorem visitsOwn (A : Chart) (v : A.D ↪ H) (i : A.D)
    (ok : (Fintype.piFinset A.menu).Nonempty) :
    visits A v (v i) = (A.menu i).image some := by
  ext a
  obtain ⟨x,hx⟩ := ok
  simp only [visits,mem_image,own]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t i,Fintype.mem_piFinset.mp ht i,rfl⟩
  rintro ⟨t,ht,rfl⟩
  refine ⟨Function.update x i t,Fintype.mem_piFinset.mpr ?_,by simp⟩
  intro j
  by_cases e : j=i
  · subst j; simpa using ht
  simpa [Function.update_of_ne e] using Fintype.mem_piFinset.mp hx j

theorem rectangle (A B : Chart) (y : Named D A.D B.D r b) (j : H) :
    Pool.palette r b A B y j = visits A (Assignment.front r b y).2 j ×ˢ visits B (back r b y) j := by
  ext p
  simp only [Pool.palette,picks,visits,mem_product,mem_image]
  constructor
  · rintro ⟨⟨e,l⟩,⟨he,hl⟩,rfl⟩
    exact ⟨⟨e,he,rfl⟩,⟨l,hl,rfl⟩⟩
  rintro ⟨⟨e,he,eq⟩,⟨l,hl,eq'⟩⟩
  exact ⟨(e,l),⟨he,hl⟩,Prod.ext eq eq'⟩

open Wide.History2754.Witness.Repeated

def point (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A B : Chart) (y : Named D A.D B.D r b) (u : ℕ) (g : H → Status)
    (j : H) (a l : Option Wide.Ticket) (flag : Bool) :=
  let t := (Assignment.front r b y).1
  let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
  if j ∈ firstOwners r b y then
    Pool.offerAt u g d (fun _ => 1) (BatchData.multiplier u g r b) (root t) (score t) j l flag
  else pairRate (v j) u a l flag

theorem factor (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A B : Chart) (y : Named D A.D B.D r b) (u : ℕ) (g : H → Status)
    (j : H) (flag : Bool) :
    unitFee d root score A B y u g j flag =
      ∑ a ∈ visits A (Assignment.front r b y).2 j, ∑ l ∈ visits B (back r b y) j,
        point d root score A B y u g j a l flag := by
  rw [←sum_product' _ _ (fun a l => point d root score A B y u g j a l flag),←rectangle]
  unfold unitFee
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨⟨e,l⟩,_,rfl⟩ := mem_image.mp hx
  have h := localClip r b y e l j
  have a := congrArg Prod.fst h
  have c := congrArg Prod.snd h
  simp only [atOwner] at a c
  simp only [point,preciseRates,atOwner,a,c]
  split <;> rfl

#print axioms factor
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
