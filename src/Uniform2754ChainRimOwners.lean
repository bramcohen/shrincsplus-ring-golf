import Uniform2754ChainRimShared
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

def status (g : H → Status) (r : H → Choice) (b : H → Run) (j : H) :=
  Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j

def earlyUnit (t : Wide.Ticket) (flag : Bool) :=
  Repeated.fee (28+t.d.val) t.j (options 8 t.j t.n) 1 flag

variable (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A B : Chart) (y : Named D A.D B.D r b) (u : ℕ) (g : H → Status)

def firstUnit (j : H) (flag : Bool) :=
  let t := (Assignment.front r b y).1
  Pool.offerAt u g d (fun _ => 1) (fun _ => 1) (root t) (score t) j none flag

theorem selected (j : H) (first : j ∈ firstOwners r b y) (a : Option Wide.Ticket) (flag : Bool) :
    point d root score A B y u g j a none flag = firstUnit d root score A B y u g j flag := by
  simp only [point,firstUnit,if_pos first,Pool.offerAt,firstOne A B y u g j first]

theorem ordinary (j : H) (off : j ∉ firstOwners r b y) (a : Wide.Ticket) (flag : Bool) :
    point d root score A B y u g j (some a) none flag =
      a.rate u 7 (status g r b j) * earlyUnit a flag := by
  simp only [point,if_neg off,pairRate,Repeated.chain,earlyUnit,status,←scaleFee,mul_one]

theorem plainLate (j : H) (off : j ∉ firstOwners r b y) (l : Wide.Ticket) (flag : Bool) :
    point d root score A B y u g j none (some l) flag =
      l.rate u 8 (status g r b j) * lateUnit l flag := by
  simp only [point,if_neg off,pairRate,lateUnit,status,←scaleFee,mul_one]

theorem empty {j : H} (bad : ¬(picks A B).Nonempty) (flag : Bool) :
    unitFee d root score A B y u g j flag = 0 := by
  simp [unitFee,Pool.palette,not_nonempty_iff_eq_empty.mp bad]

theorem pairNE {A B : Chart} (ok : (picks A B).Nonempty) :
    (Fintype.piFinset A.menu).Nonempty ∧ (Fintype.piFinset B.menu).Nonempty := by
  obtain ⟨⟨x,y⟩,h⟩ := ok
  exact ⟨⟨x,(mem_product.mp h).1⟩,⟨y,(mem_product.mp h).2⟩⟩

theorem unclaimed (j : H) (off : j ∉ firstOwners r b y)
    (e : j ∉ univ.image (Assignment.front r b y).2) (l : j ∉ univ.image (back r b y))
    (ok : (picks A B).Nonempty) (flag : Bool) :
    unitFee d root score A B y u g j flag =
      _root_.Short2755.Primary.RootGame.Alias29.Reentry.Partial.Warm.basicWeight (status g r b j) 1 flag := by
  obtain ⟨he,hl⟩ := pairNE ok
  rw [factor,visitsNone _ _ j he e,visitsNone _ _ j hl l,sum_singleton,sum_singleton]
  simp only [point,if_neg off,pairRate,status]

theorem lateOnly (j : H) (off : j ∉ firstOwners r b y)
    (e : j ∉ univ.image (Assignment.front r b y).2) (i : B.D) (l : j = back r b y i)
    (ok : (picks A B).Nonempty) (flag : Bool) :
    unitFee d root score A B y u g j flag =
      ∑ t ∈ B.menu i,t.rate u 8 (status g r b j) * lateUnit t flag := by
  obtain ⟨he,hl⟩ := pairNE ok
  subst j
  rw [factor,visitsNone _ _ _ he e,visitsOwn _ _ _ hl,sum_singleton,
    sum_image (fun _ _ _ _ e => Option.some.inj e)]
  exact sum_congr rfl fun t _ => plainLate _ _ _ _ _ _ _ _ _ off t flag

theorem unpaired (j : H) (l : j ∉ univ.image (back r b y))
    (ok : (picks A B).Nonempty) (flag : Bool) :
    unitFee d root score A B y u g j flag =
      ∑ a ∈ visits A (Assignment.front r b y).2 j,
        point d root score A B y u g j a none flag := by
  rw [factor,visitsNone _ _ j (pairNE ok).2 l]
  simp only [sum_singleton]

theorem initial (j : H) (first : j ∈ firstOwners r b y)
    (ok : (picks A B).Nonempty) (flag : Bool) :
    (∑ a ∈ visits A (Assignment.front r b y).2 j,
        point d root score A B y u g j a none flag) =
      firstUnit d root score A B y u g j flag := by
  have e : j ∉ univ.image (Assignment.front r b y).2 := by
    intro hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    have k := unspentEarly r b y i
    rw [unspent,blockFirst] at k
    exact (mem_sdiff.mp k).2 first
  rw [visitsNone _ _ j (pairNE ok).1 e,sum_singleton,selected _ _ _ _ _ _ _ _ _ first]

theorem early (j : H) (off : j ∉ firstOwners r b y)
    (i : A.D) (e : j = (Assignment.front r b y).2 i)
    (ok : (picks A B).Nonempty) (flag : Bool) :
    (∑ a ∈ visits A (Assignment.front r b y).2 j,
        point d root score A B y u g j a none flag) =
      ∑ t ∈ A.menu i,t.rate u 7 (status g r b j) * earlyUnit t flag := by
  subst j
  rw [visitsOwn _ _ _ (pairNE ok).1,sum_image (fun _ _ _ _ e => Option.some.inj e)]
  exact sum_congr rfl fun t _ => ordinary _ _ _ _ _ _ _ _ _ off t flag

#print axioms initial
#print axioms early
#print axioms lateOnly
#print axioms unclaimed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
