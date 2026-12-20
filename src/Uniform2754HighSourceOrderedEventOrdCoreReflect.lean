import Uniform2754HighSourceOrderedEventOrdCorePath

/-! Complementing every child choice reverses the chain of adjacent sites.
The map x ↦ -1-x sends each directed edge to the reverse edge. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Reflect
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

def site (x : Site) : Site := ⟨(-1-zc x).val,ZMod.val_lt _⟩

theorem coord (x : Site) : zc (site x) = -1-zc x := by
  change ((-1-zc x).val : ZMod 2049) = -1-zc x
  rw [ZMod.natCast_zmod_val]

theorem invol : Function.Involutive site := by
  intro x
  apply zc_inj
  rw [coord,coord]
  ring

theorem child (x : Site) (b : Bool) : site (step x b) = step (site x) (!b) := by
  apply zc_inj
  rw [coord,step_zc,step_zc,coord]
  cases b <;> simp <;> ring

theorem reverse (x : Site) : sh (site (sh x)) = site x := by
  apply zc_inj
  rw [sh_zc,coord,coord,sh_zc]
  ring

theorem edge (x y : Site) : sh (site x) = site y ↔ sh y = x := by
  rw [← reverse y,sh_inj.eq_iff,invol.injective.eq_iff,eq_comm]

theorem pairs (T : Finset Site) : pairsOf (T.image site) = pairsOf T := by
  have h : ((T.image site).filter fun x => sh x ∈ T.image site) =
      (T.filter fun x => sh x ∈ T).image (site ∘ sh) := by
    ext x
    simp only [mem_filter,mem_image,Function.comp_apply]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,z,hz,hz'⟩
      have e := (edge y z).mp hz'.symm
      exact ⟨z,⟨hz,e.symm ▸ hy⟩,congrArg site e⟩
    · rintro ⟨y,⟨hy,hs⟩,rfl⟩
      exact ⟨⟨_,hs,rfl⟩,y,hy,(reverse y).symm⟩
  unfold pairsOf
  rw [h,card_image_of_injective _ (invol.injective.comp sh_inj)]

theorem event (R T : Finset Site) (x : Site) :
    inEv (R.image site) (T.image site) (site x) ↔ inEv R T x := by
  simp only [inEv,← image_union,exists_mem_image,edge]
  have he (y : Site) : site y = sh (site x) ↔ sh y = x := eq_comm.trans (edge x y)
  simp only [mem_image,invol.injective.eq_iff,he]
  simp [or_comm]

theorem children (T : Finset Site) : kids (T.image site) = (kids T).image site := by
  ext x
  rw [mem_kids,mem_image]
  constructor
  · rintro ⟨_,hy,b,rfl⟩
    obtain ⟨y,hT,rfl⟩ := mem_image.mp hy
    exact ⟨step y (!b),(mem_kids T (step y (!b))).mpr ⟨y,hT,!b,rfl⟩,by rw [child,Bool.not_not]⟩
  · rintro ⟨_,hy,rfl⟩
    obtain ⟨y,hT,b,rfl⟩ := (mem_kids _ _).mp hy
    exact ⟨site y,mem_image_of_mem site hT,!b,(child y b).symm⟩

theorem valid (R T U : Finset Site) :
    coreOK (R.image site) (T.image site) (U.image site) ↔ coreOK R T U := by
  have h (x y : Site) : (∃ b, step (site x) b = site y) ↔ ∃ b, step x b = y := by
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨!b,invol.injective ?_⟩
      rw [child,Bool.not_not,hb]
    · rintro ⟨b,hb⟩
      exact ⟨!b,by rw [← child,hb]⟩
  simp only [coreOK,forall_mem_image,event,exists_mem_image,h]

theorem core (q : ℚ) (r F : ℕ → ℚ) (R : ℕ → Finset Site)
    (a b : ℕ → ℚ) (n t : ℕ) (T : Finset Site) :
    GC q r F (fun i => (R i).image site) a b n t (T.image site) =
      GC q r F R a b n t T := by
  induction n generalizing t T with
  | zero =>
    simp only [GC,image_subset_image_iff invol.injective,← image_inter _ _ invol.injective,
      card_image_of_injective _ invol.injective]
  | succ n ih =>
    rw [GC,GC,← image_inter _ _ invol.injective,card_image_of_injective _ invol.injective,
      ← image_union,pairs,children,powerset_image,sum_image (image_injective invol.injective).injOn]
    congr 2
    refine sum_congr rfl fun U _ => ?_
    simp only [valid,card_image_of_injective _ invol.injective,ih]

#print axioms core
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Reflect
