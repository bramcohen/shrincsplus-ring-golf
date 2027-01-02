import Uniform2754ChainRepairSealed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
noncomputable section
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
namespace Post
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins
variable {team : Fin 4 → H}
variable {x : H → X × Column} {r : H → Run} {b : Column} {l : Rows H}
theorem marksCorrect (old : ∀ j, ∀ x ∈ S j, (p x).site 36=w.site 36 ↔ (g j).live=true)
    (sub : ∀ j, (x j).1 ∈ S j) (runs : ∀ j, Models8 (p (x j).1) w (r j))
    (e : Sealed w (fun j => p (x j).1) b (fun j => (x j).2) R l team) :
    let o := labels (indexed l e.keys) (stamped w l)
    ∀ j, bandValid (g j) (r j) (o j) ∧ (∀ e,o j=some e → stamp w e) ∧
      x j ∈ bandBox p w (S j) (r j) (o j) ∧
      (Affects (realize ((p (x j).1).site 44) (x j).2) (realize (w.site 44) b) → o j=none) := by
  let f := indexed l e.keys
  intro o j
  have fit : ((r j).atSlot 0).central=(g j).live :=
    Bool.eq_iff_iff.mpr ((center8 (runs j)).symm.trans (old j _ (sub j)))
  by_cases z : ∃ i, f i=j
  · obtain ⟨i,rfl⟩ := z
    have u : o (f i)=some (stamped w l i) := f.injective.extend_apply _ _ _
    rw [u]
    have dark : r (f i)=.dark := by
      apply silent8 (runs _)
      refine ⟨trivial,fun n hn => ?_⟩
      rw [←extSlot _ _ (x (f i)).2 b hn]
      exact lastSilent (e.outer i) i.1.isLt n hn
    refine ⟨⟨(runs _).1,fit,?_⟩,?_,?_,?_⟩
    · rintro z q
      rw [←Option.some.inj q]
      exact ⟨dark,by unfold stamped letter; simp only;omega⟩
    · intro z q
      rw [←Option.some.inj q]
      obtain ⟨h1,h2,h3⟩ := e.markers i.1 _ (List.get_mem _ i.2)
      exact ⟨i.1,_,h1,_,h3.1,h2,rfl⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨sub _,mem_univ _⟩,e.hit i⟩
    intro h
    exact (allFree (e.outer i) i.1.isLt h).elim
  have u : o j=none := Function.extend_apply' _ _ _ z
  rw [u]
  exact ⟨⟨(runs j).1,fit,fun _ q => nomatch q⟩,(fun _ q => nomatch q),
    mem_product.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,mem_univ _⟩,fun _ => rfl⟩

end Post
end
noncomputable section
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
namespace Post
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins
variable {team : Fin 4 → H}
variable {x : H → X × Column} {r : H → Run} {b : Column} {l : Rows H}

theorem selected (old : ∀ j, ∀ x ∈ S j, (p x).site 36=w.site 36 ↔ (g j).live=true)
    (plain : ∀ j,g j=.pending ∨ g j=.centered)
    (sub : ∀ j, (x j).1 ∈ S j)
    (e : Sealed w (fun j => p (x j).1) b (fun j => (x j).2) R l team) :
    ∃ t : Whole H, valid w R g t ∧ x ∈ t.winning p w S b ∧
      (∀ j,(g j).live=true ∨ j∈t.used) := by
  choose run runs using fun j => classify8 (p (x j).1) w
  let s := univ.image team
  have u : s.card≤4 := card_image_le.trans (by simp)
  have h : Guard (fun j : ↥s => realize ((p (x j.val).1).site 44) (x j.val).2)
      (realize (w.site 44) b) :=
    (Masks.splitGuard _ _).mpr fun d => ⟨⟨team d,mem_image_of_mem _ (mem_univ _)⟩,e.team d⟩
  have f (j) (m : j∈s) :
      Affects (realize ((p (x j).1).site 44) (x j).2) (realize (w.site 44) b) := by
    obtain ⟨d,_,rfl⟩ := mem_image.mp m
    exact Masks.suppliesAffects (e.team d)
  let t : Whole H := ⟨run,labels (indexed l e.keys) (stamped w l),s⟩
  have z := marksCorrect old sub runs e
  have effects (j) (v : j ∈ s) := endEffect (runs j) (f j v)
  have good : t.fits g := ⟨fun j => (z j).1,fun j v =>
    ⟨(z j).2.2.2 (f j v),(effects j v).1⟩⟩
  have bound : ∑ i, counts l i ≤ Fintype.card H := by
    simpa [counts,Slot,Fintype.card_sigma] using Fintype.card_le_of_injective _ e.keys
  refine ⟨t,⟨fun j => (z j).2.1,good,u,?_,l,indexed l e.keys,e.layout,
    e.paid runs,rfl,bound⟩,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩,?_⟩
  · intro j
    exact statusAge (good.1 j) (plain j)
  · intro j
    rw [Whole.space]
    split
    · rename_i v
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,(effects j v).2⟩,mem_univ _⟩
    exact (z j).2.2.1
  intro j
  by_cases live : (g j).live=true
  · exact Or.inl live
  refine Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩)
  by_cases paid : (run j).toll=1
  · exact Or.inl paid
  have off : ((run j).atSlot 0).central≠true := fun q => live ((good.1 j).2.1.symm.trans q)
  have dark : run j=.dark := by
    cases z : run j <;> rw [z] at off paid <;>
      simp [Run.toll,Run.atSlot,Event.central] at off paid ⊢
    split_ifs at off <;> first | contradiction | omega
  rcases e.active j with ⟨d,m⟩|⟨d,y,v,rfl⟩|⟨d,rfl⟩
  · have a := (runs j).2 _ d.isLt
    rw [dark] at a
    exact (m a).elim
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp v
    have hit : t.marks ((l d).get i).key=some (stamped w l ⟨d,i⟩) :=
      (indexed l e.keys).injective.extend_apply (fun j => some (stamped w l j)) (fun _ => none) ⟨d,i⟩
    exact Or.inr (Or.inl (by rw [hit];rfl))
  exact Or.inr (Or.inr ⟨mem_image_of_mem _ (mem_univ _),dark⟩)
end Post
end
noncomputable section
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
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

end Post
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
