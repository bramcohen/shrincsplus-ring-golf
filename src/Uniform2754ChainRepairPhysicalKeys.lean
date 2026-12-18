import Uniform2754ChainRepairPhysicalRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical

def reuse (q z : Tile) : Prop :=
  q.1=10 ∧ z.1<10 ∧ (z.2=0 ∨ z.2=size z.1)

def imageOf {m : ℕ} (r : Fin m → Fin m) := univ.image r

def coding (g : List Tile) (r : Fin g.length → Fin g.length) :=
  (∀ i,r (r i)=r i) ∧ (∀ i,r i=i ∨ reuse (g.get i) (g.get (r i))) ∧
  g.length ≤ (imageOf r).card + 2

def ref {m : ℕ} (r : Fin m → Fin m) (i : Fin m) : ↥(imageOf r) :=
  ⟨r i,mem_image_of_mem r (mem_univ i)⟩

theorem headsCoding {f : FrameOf} {p : Tapes (Fin n)} {t h : ℕ}
    {xs : List (Cover.Mark (Fin n))}
    (e : Complete f p t h xs) (hh : h≤11) :
    let g := xs.map Cover.forget
    let c : Fin g.length ≃ Fin xs.length := finCongr (List.length_map _)
    ∃ (r : Fin g.length → Fin g.length) (v : ↥(imageOf r) ↪ Fin n),
      coding g r ∧ ∀ i,v (ref r i)=(xs.get (c i)).key := by
  intro g c
  let w (i : Fin g.length) := xs.get (c i)
  have mem (i : Fin g.length) : w i ∈ xs := List.get_mem _ _
  have inj : Function.Injective w :=
    (List.nodup_iff_injective_get.mp
      (List.Nodup.of_map _ (Cover.Band.Trail.unique _ e))).comp c.injective
  have proj (i : Fin g.length) : g.get i = Cover.forget (w i) := by
    simp [List.get_eq_getElem,g,w,c]
  have has (i : Fin g.length) : ∃ j,w j=heads xs (w i).key := by
    obtain ⟨u,h⟩ := List.mem_iff_get.mp (headSpec _ (owns (mem i))).1
    exact ⟨c.symm u,by simpa [w] using h⟩
  choose r hr using has
  have key (i : Fin g.length) : (w (r i)).key=(w i).key := by
    rw [hr]
    exact (headSpec _ (owns (mem i))).2.1
  have idem (i : Fin g.length) : r (r i)=r i := by
    apply inj
    rw [hr (r i),key,hr i]
  have kept (i : ↥(imageOf r)) : r i.val=i.val := by
    obtain ⟨u,hu⟩ := i
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact idem j
  let v : ↥(imageOf r) ↪ Fin n := ⟨fun i => (w i.val).key,by
    intro i j he
    apply Subtype.ext
    apply inj
    have same (a : ↥(imageOf r)) : w a.val=heads xs (w a.val).key := by
      simpa [kept a] using hr a.val
    exact (same i).trans ((congrArg (heads xs) he).trans (same j).symm)⟩
  refine ⟨r,v,⟨idem,?_,?_⟩,key⟩
  · intro i
    by_cases u : r i = i
    · exact Or.inl u
    right
    have other : w i ≠ heads xs (w i).key := by
      intro h
      exact u (inj ((hr i).trans h.symm))
    obtain ⟨ret,a,b⟩ := (atMostTwo e hh _ (owns (mem i)) _ (mem i) rfl).resolve_left other
    rw [proj i,proj (r i),hr i]
    exact ⟨a,(returnInfo e hh _ ret).1,b⟩
  have sub : owners xs ⊆ (imageOf r).image (fun i => (w i).key) := by
    intro a ha
    obtain ⟨j,u⟩ := List.mem_iff_get.mp (headSpec a ha).1
    refine mem_image.mpr ⟨_,mem_image_of_mem r (mem_univ (c.symm j)),?_⟩
    rw [key]
    unfold w; rw [Equiv.apply_symm_apply,u]; exact (headSpec a ha).2.1
  refine (show g.length=xs.length from List.length_map _).le.trans ?_
  exact (twoExtra e hh).trans (Nat.add_le_add_right ((card_le_card sub).trans card_image_le) _)

#print axioms headsCoding
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

