import Uniform2754OrderedRetiredSource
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered (batchOf takeTicket)

def population (k : Fin 3) (A : Finset (Core k)) := batchOf (onCore k A)

theorem inPopulation {x : Ticket} :
    x∈population k A ↔ (Reentry.draw k x).1∈A := takeTicket _ _

private theorem fiberCount {X Y Z : Type} [Fintype Z] (f : X ≃ Y × Z)
    (U : Finset X) (A : Finset Y) (hU : ∀ x, x ∈ U ↔ (f x).1 ∈ A) :
    U.card = A.card * Fintype.card Z := by
  have eq : U.image f = A ×ˢ univ := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨(hU _).mp hy,mem_univ ((f y).2)⟩
    intro h
    refine mem_image.mpr ⟨f.symm x,(hU _).mpr ?_,Equiv.apply_symm_apply _ _⟩
    rw [Equiv.apply_symm_apply]
    exact (mem_product.mp h).1
  have count := congrArg Finset.card eq
  rwa [card_image_of_injective _ f.injective,card_product,card_univ] at count

theorem populationCount (k : Fin 3) (A : Finset (Core k)) :
    (population k A).card = A.card * Fintype.card (Paths.Vector11 × PhysicalRanks.Column × Event.Other k) := by
  exact fiberCount (Reentry.draw k) _ _ (fun _ => inPopulation)

theorem populationSparse (sp : Sparse (routeOf k) blank A date A.card) :
    Sparse (Event.path k) blank (population k A) date (population k A).card := by
  intro V sub same
  let U := V.image fun x => (Reentry.draw k x).1
  have inc : U ⊆ A := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact inPopulation.mp (sub hx)
  have fibers : V ⊆ population k U := fun x hx => inPopulation.mpr (mem_image_of_mem _ hx)
  have charge := sp U inc (by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    refine ⟨rfl,fun l low hi => ?_⟩
    rw [Reentry.sameDir k a l hi,Reentry.sameDir k b l hi]
    exact (same a ha b hb).2 l low hi)
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card fibers))
    (by positivity)) ?_
  rw [populationCount,populationCount,Nat.cast_mul,Nat.cast_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right charge (Nat.cast_nonneg _)

theorem Release.tickets {origin : Site} (h : Release origin B s date (routeOf k) A D)
    (hi : s ≤ 44) : Release origin B s date (Event.path k) (population k A) D := by
  refine ⟨populationSparse h.native,h.physical,?_⟩
  intro x hx y hy same
  have eq : suffixBits (routeOf k) date (Reentry.draw k x).1 = suffixBits play date y := by
    refine Eq.trans ?_ same
    funext l
    exact Reentry.sameDir k x (date+l.val) (by omega)
  have ok := h.align _ (inPopulation.mp hx) _ hy eq
  refine ⟨?_,?_⟩
  · rw [ok.site,Reentry.drawSite k x s hi]
  intro i lo lt
  rw [ok.bits i lo lt,Reentry.sameDir k x i lt]
  rfl
#print axioms Release.tickets

variable {G d : ℕ} {accept : Bool → Prop} {charge : Lane → ℚ}

theorem Supplied.tickets (h : Supplied w s G d (routeOf k) A accept charge) (hi : s ≤ 44) :
    Supplied w s G d (Event.path k) (population k A) accept charge := by
  obtain ⟨r,U,one,st,rel,flags,fee⟩ := h.realize
  exact ⟨⟨r,U,one,st,rel.tickets hi,flags,fee⟩⟩

theorem PlainSource.tickets (h : PlainSource w s (routeOf k) A accept charge) (hi : s ≤ 44) :
    PlainSource w s (Event.path k) (population k A) accept charge := by
  obtain ⟨r,U,one,st,rel,flags,fee⟩ := h.realize
  exact ⟨⟨r,U,one,st,rel.tickets hi,flags,fee⟩⟩
#print axioms Supplied.tickets
#print axioms PlainSource.tickets
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
