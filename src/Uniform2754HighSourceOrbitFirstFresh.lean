import Uniform2754HighSourceOrbitFirstAssign
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
abbrev Family (n : ℕ) := Fin n → Ticket → Prop
def matched (f : FrameOf) (k : Fin 3) (t : ℕ) (g : ℤ) (z : Spot) (x : Ticket) :=
  0 ≤ z.2 ∧ z.2 ≤ g*size z.1 ∧ f.atSite z.1 ((Event.path k x).site (t+z.1)) (1024+z.2)

def assignedFresh (f : FrameOf) (k : Fin 3) (t : ℕ) (g : ℤ) (H : Family n)
    (s : Finset Spot) (U : Finset (Fin n)) (b : Bucket n) :=
  history H b ∧ ∃ e : ↥U ≃ ↥s, ∀ i : ↥U,matched f k t g (e i).val (b i.val)

theorem freshUnion (k : Fin 3) (H : Family n) (s : Finset Spot) (T : Finset (Fin n))
    (U : Finset (Fin n)) (sub : U ⊆ T) (card : U.card=s.card) (r : Fin n → ℚ)
    (hit : ∀ a ∈ T, ∀ z∈s, probability (fun x => H a x ∧ matched f k t g z x)
      ≤ probability (H a) * r a) :
    probability (assignedFresh f k t g H s U) ≤
      probability (history H) * (s.card.factorial:ℚ) * ∏ a ∈ U,r a := by
  let e : ↥U ≃ ↥s := Fintype.equivOfCardEq (by simp [card])
  let Q (σ : Equiv.Perm ↥s) (b : Bucket n) :=
    history H b ∧ ∀ i : ↥U, matched f k t g (σ (e i)).val (b i.val)
  have bound (σ : Equiv.Perm ↥s) : probability (Q σ) ≤
      probability (history H) * ∏ a∈U,r a := by
    let P (a : Fin n) (x : Ticket) :=
      if h : a∈U then matched f k t g (σ (e ⟨a,h⟩)).val x else False
    refine le_trans ?_ (historyHit U U (Subset.refl _) H P r ?_)
    · apply probMono
      intro b m
      refine ⟨m.1,?_⟩
      intro a ha
      simp only [liveSet,mem_filter]
      exact ⟨ha,by simpa [P,ha] using m.2 ⟨a,ha⟩⟩
    intro a ha
    simpa only [P,dif_pos ha] using hit a (sub ha) _ (σ (e ⟨a,ha⟩)).property
  have sum := bucketUnion (assignedFresh f k t g H s U) univ Q
    (fun _ => probability (history H) * ∏ a∈U,r a) (by
      rintro b ⟨h,w,v⟩
      exact ⟨e.symm.trans w,mem_univ _,h,fun z => by simpa using v z⟩) (fun σ _ => bound σ)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_coe,nsmul_eq_mul] at sum
  exact sum.trans (le_of_eq (by ring))

theorem freshPrice (k : Fin 3) (H : Family n) (s : Finset Spot) (T : Finset (Fin n))
    (r : Fin n → ℚ)
    (hit : ∀ a ∈ T, ∀ z∈s, probability (fun x => H a x ∧ matched f k t g z x)
      ≤ probability (H a) * r a) :
    charge f k t g (history H) T s ≤ probability (history H) * orderedCost T r s.card := by
  rw [orderedCost,subsetCost,←mul_assoc,mul_sum]
  refine bucketUnion _ _ (assignedFresh f k t g H s) _ ?_
    (fun U h => freshUnion k H s T U (mem_powersetCard.mp h).1 (mem_powersetCard.mp h).2 r hit)
  rintro b ⟨old,a,m⟩
  let U := univ.image a
  have sub : U ⊆ T := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (m j).1
  have card : U.card=s.card := by simp [U,card_image_of_injective _ a.injective]
  let g' (x : ↥s) : ↥U := ⟨a x,mem_image_of_mem _ (mem_univ _)⟩
  have onto : Function.Bijective g' := by
    constructor
    · intro z y same
      exact a.injective (congrArg (fun x : ↥U => x.val) same)
    intro z
    obtain ⟨i,_,e⟩ := mem_image.mp z.property
    exact ⟨i,Subtype.ext e⟩
  let e := Equiv.ofBijective g' onto
  refine ⟨U,mem_powersetCard.mpr ⟨sub,card⟩,old,e.symm,?_⟩
  intro i
  obtain ⟨x,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  exact (m x).2
#print axioms freshPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
