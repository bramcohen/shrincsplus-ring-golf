import RootFitsRetry
namespace Short2755.Primary.RootGame.FitsCert
open Windows RateAudit Finset Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.CodeW Offer
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Masks
variable (F : Frozen)
def observed (p : P) := failure F (pos p)
def missing := univ.filter fun p => observed F p ≠ none
def tails := (univ.filter fun p => observed F p = some 2).image (fun p : P => p.2.2)
def branches := (univ.filter fun p => observed F p = some 1).image Prod.snd
def leaves := (missing F).filter fun p => p.2 ∉ branches F ∧ p.2.2 ∉ tails F

structure Caps : Prop where
  leaf : (leaves F).card ≤ 614407
  branch : (branches F).card ≤ 82
  tail : (tails F).card ≤ 2

def mask (h : Caps F) : Bad :=
  ⟨leaves F,branches F,tails F,h.leaf,h.branch,h.tail⟩

-- Closing a failed suffix must never remove a successful location.
structure Closed : Prop where
  branch : ∀ p q : P, observed F p = some 1 → p.2 = q.2 → observed F q ≠ none
  tail : ∀ p q : P, observed F p = some 2 → p.2.2 = q.2.2 → observed F q ≠ none
  top : ∀ p : P, observed F p ≠ some 3

attribute [local irreducible] Offer.failure live
theorem exactMask (h : Caps F) : Ordinary F (mask F h) ↔ Closed F := by
  have liveAt (p : P) : p ∈ live (mask F h) ↔
      p ∉ leaves F ∧ p.2 ∉ branches F ∧ p.2.2 ∉ tails F := by
    simp only [live,mem_sdiff,mem_univ,true_and,mem_union,firstCut,secondCut,mem_product,
      mask,not_or,and_assoc]
  have tb (p : P) (hp : observed F p=some 2) : p.2.2 ∈ tails F :=
    mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  have bb (p : P) (hp : observed F p=some 1) : p.2 ∈ branches F :=
    mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  constructor
  · intro o
    have ok (p : P) : observed F p=none → p ∈ live (mask F h) := (o.ok p).mp
    exact ⟨fun p q hp e n => ((liveAt q).mp (ok q n)).2.1 (e ▸ bb p hp),
      fun p q hp e n => ((liveAt q).mp (ok q n)).2.2 (e ▸ tb p hp),o.three⟩
  · intro c
    refine ⟨?_,tb,c.top⟩
    intro p
    change observed F p=none ↔ _
    rw [liveAt]
    constructor
    · intro n
      refine ⟨fun m => (mem_filter.mp (mem_filter.mp m).1).2 n,?_,?_⟩
      · intro z
        obtain ⟨q,u,e⟩ := mem_image.mp z
        exact c.branch q p (mem_filter.mp u).2 e n
      · intro z
        obtain ⟨q,u,e⟩ := mem_image.mp z
        exact c.tail q p (mem_filter.mp u).2 e n
    · rintro ⟨x,y,z⟩
      by_contra hp
      exact x (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,y,z⟩)

#print axioms exactMask
end Masks
end
end Short2755.Primary.RootGame.FitsCert
