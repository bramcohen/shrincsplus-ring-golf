import Uniform2754ChainRepairGapClass
import Uniform2754ChainLateProofPrunedPrice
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


namespace GapEdges
variable {xs ys : Demand n}

def taggedFirsts (xs : Demand n) (D : Finset Tile) (T : Finset (Fin n))
    (σ : Equiv.Perm (Fin D.card)) : Prop :=
  owners xs = T ∧ ∃ h : T.card = D.card, ∀ a : T,
    home xs a.val = (D.equivFin.symm (σ (T.equivFinOfCardEq h a))).val

theorem encodeFirsts (r : Regular xs) (D : Finset Tile)
    (e : (xs.map forget).toFinset \ seen xs = D) :
    owners xs ∈ (univ : Finset (Fin n)).powersetCard D.card ∧
      ∃ σ, taggedFirsts xs D (owners xs) σ := by
  have eq : (owners xs).image (home xs) = D := r.firsts.trans e
  have size : (owners xs).card = D.card := by
    rw [←eq,card_image_of_injOn r.headInj]
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
  let u : ↥(owners xs) → ↥D := fun a => ⟨home xs a.val,by
    rw [←eq];exact mem_image_of_mem _ a.property⟩
  have inj : Function.Injective u := by
    intro a b h
    exact Subtype.ext (r.headInj a.property b.property (congrArg Subtype.val h))
  let v := Equiv.ofBijective u ((Fintype.bijective_iff_injective_and_card u).mpr
    ⟨inj,by simpa using size⟩)
  let c := (owners xs).equivFinOfCardEq size
  refine ⟨c.symm.trans (v.trans D.equivFin),rfl,size,?_⟩
  intro a
  change home xs a.val = (D.equivFin.symm (D.equivFin (v (c.symm (c a))))).val
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem sameFirsts {D : Finset Tile} {T : Finset (Fin n)} {σ : Equiv.Perm (Fin D.card)}
    (r : Regular xs) (q : Regular ys) (p : xs.map forget = ys.map forget)
    (w : seen xs = seen ys) (a : taggedFirsts xs D T σ) (b : taggedFirsts ys D T σ) :
    xs = ys := by
  obtain ⟨ax,h,f⟩ := a
  obtain ⟨ay,_,g⟩ := b
  apply uniqueMarks p
  have same : ∀ z ∈ xs, ∀ t ∈ ys, forget z=forget t → z.key=t.key := by
    intro z hz t ht e
    have h1 := r.locate hz
    rw [p,w,e,q.locate ht] at h1
    have a1 : z.key ∈ T := ax ▸ owns hz
    have a2 : t.key ∈ T := ay ▸ owns ht
    have h2 := (g ⟨t.key,a2⟩).symm.trans (h1.trans (f ⟨z.key,a1⟩))
    exact congrArg Subtype.val ((T.equivFinOfCardEq h).injective
      (σ.injective (D.equivFin.symm.injective (Subtype.ext h2.symm))))
  have helper : ∀ (l m : Demand n), l ⊆ xs → m ⊆ ys → l.map forget = m.map forget →
      l.map Mark.key = m.map Mark.key := by
    intro l
    induction l with
    | nil => intro m _ _ h;cases m <;> simp at h ⊢
    | cons z l ih =>
      rintro (_|⟨t,m⟩) hl hm h
      · simp at h
      simp only [List.map_cons,List.cons.injEq] at h ⊢
      exact ⟨same z (hl (by simp)) t (hm (by simp)) h.1,
        ih m (fun _ hu => hl (List.mem_cons_of_mem _ hu))
          (fun _ hu => hm (List.mem_cons_of_mem _ hu)) h.2⟩
  exact helper xs ys (List.Subset.refl _) (List.Subset.refl _) p
#print axioms sameFirsts
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
