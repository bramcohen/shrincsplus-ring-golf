import Uniform2754ChainRepairCohort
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


namespace Coins

abbrev Template := List (List Wide.Ticket)
def tags (Y : Wide.Repair.Offer (Fin n)) : Template := Y.map (List.map Prod.snd)
def labelSeq (Y : Wide.Repair.Offer (Fin n)) := Y.flatten.map Prod.fst

theorem flattenTags (Y : Wide.Repair.Offer (Fin n)) :
    (tags Y).flatten=Y.flatten.map Prod.snd := by
  induction Y with
  | nil => rfl
  | cons x Y ih => simp only [tags,List.map_cons,List.flatten_cons,List.map_append] at ih ⊢;rw [ih]

theorem rowRecovery {x y : Wide.Repair.Row (Fin n)} (h : x.map Prod.snd=y.map Prod.snd)
    (p : x.map Prod.fst=y.map Prod.fst) : x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      obtain ⟨l,r⟩ := List.cons.inj h
      obtain ⟨f,g⟩ := List.cons.inj p
      exact congrArg₂ List.cons (Prod.ext f l) (ih r g)

theorem recoverNames {Y Z : Wide.Repair.Offer (Fin n)}
    (h : tags Y=tags Z) (p : labelSeq Y=labelSeq Z) : Y=Z := by
  induction Y generalizing Z with
  | nil => cases Z <;> simp_all [tags]
  | cons a x ih =>
    cases Z with
    | nil => simp [tags] at h
    | cons b y =>
      obtain ⟨l,r⟩ := List.cons.inj (show a.map Prod.snd::tags x=b.map Prod.snd::tags y from h)
      simp only [labelSeq,List.flatten_cons,List.map_append] at p
      have s : (a.map Prod.fst).length=(b.map Prod.fst).length := by
        simpa using congrArg List.length l
      obtain ⟨f,g⟩ := List.append_inj p s
      exact congrArg₂ List.cons (rowRecovery l f) (ih r g)

theorem listKey (X : Finset (Fin n)) (j : ℕ) (L : List (Fin n)) (a : L.length=j)
    (d : L.Nodup) (p : ∀ i∈L,i∈X) :
    ∃ f : Fin j ↪ ↥X,L=List.ofFn (fun i => (f i).val) := by
  subst j
  refine ⟨⟨fun i => ⟨L.get i,p _ (List.get_mem L i)⟩,?_⟩,?_⟩
  · intro i k h
    exact (List.nodup_iff_injective_get.mp d) (congrArg Subtype.val h)
  exact (List.ofFn_get L).symm

theorem nameCount (U A : Finset (Fin n)) (a : A ⊆ U)
    (D : Finset (Wide.Repair.Offer (Fin n))) (T : Template)
    (ok : ∀ Y∈D, tags Y=T ∧ marksOf Y⊆U ∧ (labelSeq Y).Nodup ∧ Disjoint A (marksOf Y)) :
    D.card ≤ (U.card-A.card).descFactorial T.flatten.length := by
  let X := U \ A
  let F (f : Fin T.flatten.length ↪ ↥X) := List.ofFn (fun i => (f i).val)
  have inj : Set.InjOn (labelSeq (n:=n)) ↑D :=
    fun y h z m => recoverNames ((ok y h).1.trans (ok z m).1.symm)
  have sub : D.image labelSeq ⊆ univ.image F := by
    intro r e
    obtain ⟨y,v,rfl⟩ := mem_image.mp e
    obtain ⟨t,g,d,l⟩ := ok y v
    have j : (labelSeq y).length=T.flatten.length := by rw [←t,flattenTags,labelSeq,List.length_map,List.length_map]
    obtain ⟨f,h⟩ := listKey X _ _ j d (by
      intro i m
      have e : i∈marksOf y := List.mem_toFinset.mpr m
      exact mem_sdiff.mpr ⟨g e,disjoint_right.mp l e⟩)
    exact mem_image.mpr ⟨f,mem_univ _,h.symm⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_image_of_injOn inj,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_coe,show X.card=U.card-A.card from card_sdiff_of_subset a] at h
  exact h
#print axioms nameCount
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

