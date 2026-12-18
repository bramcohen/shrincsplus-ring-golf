import Uniform2754ChainRepairSelected
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
namespace Post
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins

def full (w : Path) (R : Ranks H) (g : H → Status) (t : Whole H) :=
  valid w R g t ∧ ∀ j,(g j).live=true ∨ j∈t.used

def space (p : X → Path) (w : Path) (S : H → Finset X) (R : Ranks H) (b : Column) :=
  (Fintype.piFinset fun j => S j ×ˢ (univ:Finset Column)).filter fun x =>
    ∃ l f,Sealed w (fun j => p (x j).1) b (fun j => (x j).2) R l f

theorem allBill (h0 : ∀ j, Input p w (S j) (g j) (W j)) (R : Ranks H) :
    ∃ A : Finset (Whole H), (∀ t ∈ A, full w R g t) ∧
    (∑ b, ((space p w S R b).card:ℚ)) ≤
      1020^(Fintype.card H+1)* ∑ t ∈ A, pay W (tag8 t) := by
  let B := fun b => space p w S R b
  have existsPlan (b : Column) (x : ↥(B b)) :
      ∃ t : Whole H, full w R g t ∧ x.val ∈ t.winning p w S b := by
    obtain ⟨v,q⟩ := mem_filter.mp x.property
    obtain ⟨l,f,e⟩ := q
    obtain ⟨t,d,j,m⟩ := selected (fun j => (h0 j).start) (fun j => (h0 j).basic) (x:=x.val) (R:=R) (b:=b)
      (fun j => (mem_product.mp (Fintype.mem_piFinset.mp v j)).1) e
    exact ⟨t,⟨d,m⟩,j⟩
  choose f hf using existsPlan
  let A := univ.biUnion fun b => univ.image (f b)
  have ok : ∀ t ∈ A, full w R g t := by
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
  exact sum_le_sum (fun t ht => passBill t h0 (ok t ht).1)

#print axioms allBill
end Post
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
