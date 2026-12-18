import Uniform2754ChainRimStarts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated

variable (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A B : Chart) (y : Named D A.D B.D r b) (u : ℕ) (g : H → Status) (j : H)


def promised (a : ℚ) (co : Bool → ℚ) : Prop :=
  (∀ t ∈ visits A (Assignment.front r b y).2 j,j ∈ firstOwners r b y ∨ t ≠ none) ∧
  Bounded (fun flag => ∑ t ∈ visits A (Assignment.front r b y).2 j,
    point d root score A B y u g j t none flag) a co

def initialMenu :=
  let t := (Assignment.front r b y).1
  if root t = some j then anchor d else firstMenu d (root t).isSome (score t j)

variable {d root score A B y u g j} {a : ℚ} {co : Bool → ℚ}

theorem promisedFirst (first : j ∈ firstOwners r b y)
    (ok : (picks A B).Nonempty) (h : startsAt u (g j) d a) :
    promised d root score A B y u g j a (initialMenu d root score A B y j) := by
  refine ⟨fun _ _ => .inl first,?_⟩
  simp only [initial d root score A B y u g j first ok,firstUnit,Pool.offerAt,one_mul,div_one,initialMenu]
  split_ifs
  · exact anchorRate h
  · exact initialRate h _ _

theorem promisedEarly (off : j ∉ firstOwners r b y) (i : A.D)
    (e : j = (Assignment.front r b y).2 i) (ok : (picks A B).Nonempty)
    (h : startsAt u (status g r b j) d a) (lo : ∀ t ∈ A.menu i,d.val ≤ t.d.val) :
    promised d root score A B y u g j a (menu (A.menu i) earlyUnit) := by
  constructor
  · intro t ht
    rw [e,visitsOwn _ _ i (pairNE ok).1] at ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact .inr (by simp)
  simp only [early d root score A B y u g j off i e ok]
  exact earlyPrice h _ lo

theorem nonshared (p : promised d root score A B y u g j a co)
    (ok : (picks A B).Nonempty) (l : j ∉ univ.image (back r b y))
    (pos : 0 ≤ a) (k : ℕ) :
    quoted k (unitFee d root score A B y u g j) (a,padded k co) := by
  apply within _ pos
  simp only [Bounded,unpaired d root score A B y u g j l ok]
  exact p.2

theorem pairedQuote (p : promised d root score A B y u g j a co)
    (ok : (picks A B).Nonempty) (i : B.D) (l : j = back r b y i) (k : ℕ) :
    quoted k (unitFee d root score A B y u g j) (a * co true,padded k (menu (B.menu i) lateUnit)) :=
  within (shareCap (B.menu i)
    (reusePrice d root score A B y u g j i l (pairNE ok).2 p.1) p.2)
    ((p.2 true).1.trans (p.2 true).2) k

theorem nonsharedLate (off : j ∉ firstOwners r b y)
    (e : j ∉ univ.image (Assignment.front r b y).2) (ok : (picks A B).Nonempty)
    (i : B.D) (l : j = back r b y i) (h : startsAt u (status g r b j) d a)
    (pos : 0 ≤ a) (k : ℕ) :
    quoted k (unitFee d root score A B y u g j) (a,padded k (menu (B.menu i) lateUnit)) := by
  apply within _ pos
  simp only [Bounded,lateOnly d root score A B y u g j off e i l ok]
  exact latePrice h _

theorem freshLate (off : j ∉ firstOwners r b y)
    (e : j ∉ univ.image (Assignment.front r b y).2) (ok : (picks A B).Nonempty)
    (i : B.D) (l : j = back r b y i) (w : ℕ)
    (price : ∀ t ∈ B.menu i,t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048) (k : ℕ) :
    quoted k (unitFee d root score A B y u g j)
      (1,padded k (fun f => fresh (B.menu i) w f / 2048)) := by
  refine within ?_ zero_le_one k
  intro f
  have x := freshCap _ w u (status g r b j) _ (lateOnly d root score A B y u g j off e i l ok) price f
  exact ⟨x.1,x.2.trans_eq (by ring)⟩

#print axioms promisedFirst
#print axioms promisedEarly
#print axioms pairedQuote
#print axioms nonsharedLate
#print axioms freshLate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
