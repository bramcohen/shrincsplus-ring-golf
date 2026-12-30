import HeavyCarryRead2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

namespace Carry
open _root_.Uniform2752.Spill (hits)

open Recovery
variable (l : Timeline) (N : Fin 5) (x : Core k)
variable (f : Setting) (B : Finset (Index k l N q)) (h : ↥B → Reference q k j l f)
  (T : Finset (↥B × Orders l f))
variable (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))
  {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)

def imageAt (g : Fin m → Fin q) (i : Fin q) :=
  (J.filter fun p => names p = g).image fun p => tapes k l N f B T p i

theorem hit (p : ↥T) (hp : p ∈ J) (i : Fin q) :
    tapes k l N f B T p i ∈ imageAt k l N f B T J names (names p) i :=
  mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩,rfl⟩

theorem from_image (g : Fin m → Fin q) (i : Fin q) {a : Tape k}
    (ha : a ∈ imageAt k l N f B T J names g i) :
    ∃ p ∈ J, names p = g ∧ tapes k l N f B T p i = a := by
  obtain ⟨p,hp,eq⟩ := mem_image.mp ha
  exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2,eq⟩

structure Rows : Prop where
  known : ∀ u ∈ B, Known k l N x u
  supported : ∀ u ∈ B, u.1 ∈ Fintype.piFinset (supportSet k x S)
  ref : ∀ u : ↥B, Refers k j l N x f u.val (h u)
  trial : ∀ p : ↥T, Realized k j s l N d x f v p.val.1.val (h p.val.1) p.val.2 y (t p)

theorem rows_of_live (D : Finset (List Arc)) (n c : List Arc → ℕ)
    (sub : B ⊆ liveSet s k j l D n c N d x S)
    (ref : ∀ u : ↥B, Refers k j l N x f u.val (h u))
    (trial : ∀ p : ↥T, Realized k j s l N d x f v p.val.1.val (h p.val.1) p.val.2 y (t p)) :
    Rows k j l N x f B h T S v y s d t := by
  refine ⟨fun u hu => of_live k j l N x s D n c d S u (sub hu),?_,ref,trial⟩
  exact fun u hu => (mem_product.mp (mem_filter.mp (sub hu)).1).1

variable (data : Rows k j l N x f B h T S v y s d t)
include data in
theorem supported (g : Fin m → Fin q) (i : Fin q) :
    imageAt k l N f B T J names g i ⊆ supportSet k x S i := by
  intro a ha
  obtain ⟨p,_,_,rfl⟩ := from_image k l N f B T J names g i ha
  exact Fintype.mem_piFinset.mp (data.supported _ p.val.1.property) i
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.hit
#print axioms MarkerTerms.Paid.Carry.from_image
#print axioms MarkerTerms.Paid.Carry.rows_of_live
#print axioms MarkerTerms.Paid.Carry.supported
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
