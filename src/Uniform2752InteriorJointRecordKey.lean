import Uniform2752InteriorHistoryReplay

/-! JointRecordKey2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {ι ρ Λ : Type} [LinearOrder ρ]

structure RecordKey (M : Model ι ρ) (I : Finset ρ) (e : Λ) where
  plan : M.Plan I
  label : ι → Λ
  defaulted : ∀ j ∉ plan.present, label j = e

namespace RecordKey
variable {M : Model ι ρ} {I : Finset ρ} {e : Λ}

def pack (e : Λ) (p : M.Plan I) (f : ι → Λ) : RecordKey M I e where
  plan := p
  label j := if j ∈ p.present then f j else e
  defaulted _ h := if_neg h

theorem readPack (p : M.Plan I) (f : ι → Λ) (j : ι) (h : j ∈ p.present) :
    (pack e p f).label j = f j := if_pos h

theorem unique (x y : RecordKey M I e) (terms : x.plan.terms = y.plan.terms)
    (labels : ∀ j ∈ x.plan.present, x.label j = y.label j) : x = y := by
  rcases x with ⟨⟨s,vs,os⟩,f,hf⟩
  rcases y with ⟨⟨t,vt,ot⟩,g,hg⟩
  change s = t at terms
  subst t
  have eq : f = g := by
    funext j
    by_cases h : j ∈ (⟨s,vs,os⟩ : M.Plan I).present
    · exact labels j h
    exact (hf j h).trans (hg j h).symm
  subst g
  rfl

variable [Fintype ι] [Fintype ρ] [Fintype Λ]

instance : Fintype (RecordKey M I e) :=
  Fintype.ofInjective (fun x : RecordKey M I e => (x.plan.terms,x.label))
    (fun x y eq => unique x y (congrArg Prod.fst eq)
      (fun j _ => congrFun (congrArg Prod.snd eq) j))

def emptySource (p : M.Plan I) : p.Sources where
  heads := ∅
  tail := id
  sub := empty_subset _
  last := fun _ h => (notMem_empty _ h).elim
  source := fun _ h => (notMem_empty _ h).elim

def histories (W : Finset (RecordKey M I e))
    (src : ∀ x ∈ W, x.plan.Sources) (base : RecordKey M I e → ι → ℚ)
    (pos : ∀ x ∈ W, ∀ j, 0 ≤ base x j) :
    Histories M I (RecordKey M I e) Λ where
  W := W
  plan := RecordKey.plan
  src x := if h : x ∈ W then src x h else emptySource x.plan
  base := base
  pos := pos
  label := RecordKey.label
  unique x _ y _ := unique x y

#print axioms readPack
#print axioms unique
#print axioms histories
end RecordKey
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
