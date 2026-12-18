import Alias29PinWideOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



abbrev Bids (H : Type) := (H → Option Ticket) × (H → Option Ticket)
def pairBox (p : X → Path) (Z : H → Finset X) (w : Path) (o : Bids H) :=
  fun j => (Z j).filter fun x =>
    (∀ t,o.1 j=some t → t.keeps 28 (p x) w) ∧ (∀ t,o.2 j=some t → t.keeps 32 (p x) w)
def accepted (q z : ℕ) (r b : H → Run) (x : Row H 7) (y : Row H 8) (o : Bids H) :=
  approved 28 q z (deficient r 7 x) r o.1 ∧ approved 32 q z (deficient b 8 y) b o.2 ∧
  ∀ j t,o.1 j=some t → b j=.dark
theorem quietNext {a : Path} {t : Ticket} {b : Run} (m : Models a w 32 b)
    (h : t.keeps 28 a w) : b=.dark := by
  obtain ⟨x,l,u,e⟩ := inGroup.hit h
  have sz := size_pos t.j
  have k : markAt a w (28+t.d.val) t.j x := ⟨l,by omega,e⟩
  have sm := t.small
  by_contra d
  obtain ⟨_,lo,hi⟩ := Run.span m.1 d
  exact Run.definite m.1 le_rfl lo (((m.2 _ (lo.trans_le hi)).symm).trans
    (afterSilent k (by omega) (by omega) (by omega : 28+t.d.val < 32+b.first) (by omega)))
def twoPermits (a : H → Path) (w : Path) (q z : ℕ) (x : Row H 7) (y : Row H 8) :=
  permits a w 28 q z (fun d => d ∈ loss a w 7 x) ∧
  permits a w 32 q z (fun d => d ∈ loss a w 8 y)
theorem combo [DecidableEq X] (V : H → Finset X) {r b : H → Run}
    (m : ∀ j,∀ x ∈ V j,Models (p x) w 28 (r j))
    (n : ∀ j,∀ x ∈ V j,Models (p x) w 32 (b j))
    (x : Row H 7) (y : Row H 8) (q z : ℕ) :
    ∃ A : Finset (Bids H),
      (∀ o ∈ A, accepted q z r b x y o) ∧
      (∑ a ∈ Fintype.piFinset V,Masks.ind (twoPermits (p ∘ a) w q z x y) * finalValue w (p ∘ a)) ≤
      ∑ o ∈ A,∑ a ∈ Fintype.piFinset (pairBox p V w o),finalValue w (p ∘ a) := by
  let L := (Fintype.piFinset V).filter fun a => twoPermits (p ∘ a) w q z x y
  have existsPlan (a : ↥L) : ∃ o, accepted q z r b x y o ∧
      a.val ∈ Fintype.piFinset (pairBox p V w o) := by
    obtain ⟨v,e⟩ := mem_filter.mp a.property
    have sub := Fintype.mem_piFinset.mp v
    obtain ⟨f,hf,tf⟩ := approve (a:=p ∘ a.val) (w:=w) (r:=r) x
      (fun j => m j _ (sub j)) e.1
    obtain ⟨o,ho,to1⟩ := approve (a:=p ∘ a.val) (w:=w) (r:=b) y
      (fun j => n j _ (sub j)) e.2
    exact ⟨(f,o),⟨hf,ho,fun j t ht => quietNext (n j _ (sub j)) (tf j t ht).2⟩,
      Fintype.mem_piFinset.mpr fun j => mem_filter.mpr
        ⟨sub j,fun t h => (tf j t h).2,fun t h => (to1 j t h).2⟩⟩
  choose f hf using existsPlan
  let A := univ.image f
  refine ⟨A,?_,?_⟩
  · intro o ho
    obtain ⟨a,_,rfl⟩ := mem_image.mp ho
    exact (hf a).1
  simp only [Masks.ind,ite_mul,one_mul,zero_mul,←sum_filter]
  change (∑ a ∈ L,finalValue w (p ∘ a)) ≤ _
  rw [←sum_attach]
  rw [←sum_fiberwise_of_maps_to (show ∀ a ∈ L.attach,f a ∈ A from
    fun _ _ => mem_image_of_mem f (mem_univ _))]
  apply sum_le_sum
  intro o _
  let B := L.attach.filter (fun a => f a=o)
  rw [←sum_image (f:=fun a => finalValue w (p ∘ a)) (g:=Subtype.val)
    (show Set.InjOn Subtype.val (B : Set ↥L) from Subtype.val_injective.injOn)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => finalNN _ _)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  rw [←(mem_filter.mp hb).2]
  exact (hf b).2
#print axioms combo
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
