import HeavyRootColumn2752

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

namespace Recovery

variable {c n : ℕ} (e g : ListKey (Fin q) c n)

theorem image_eq (A : Finset (Fin q)) (h : A.card = c)
    (eq : ∀ i : Fin c, e (.inl i) = (GuardPower.Exchange.order A h i).val) :
    leftNames e = A := by
  ext i
  rw [leftNames,mem_image]
  constructor
  · rintro ⟨b,_,rfl⟩
    rw [eq]
    exact (GuardPower.Exchange.order A h b).property
  intro hi
  obtain ⟨b,hb⟩ := (GuardPower.Exchange.order A h).surjective ⟨i,hi⟩
  exact ⟨b,mem_univ _,(eq b).trans (congrArg Subtype.val hb)⟩

theorem key_eq (he : e ∈ GuardPower.Exchange.canonical c n)
    (hg : g ∈ GuardPower.Exchange.canonical c n)
    (home : leftNames e = leftNames g) (exts : ∀ i, e (.inr i) = g (.inr i)) :
    e = g := by
  obtain ⟨A,ha,ea⟩ := (mem_filter.mp he).2
  obtain ⟨B,hb,gb⟩ := (mem_filter.mp hg).2
  have ab := (image_eq e A ha ea).symm.trans (home.trans (image_eq g B hb gb))
  subst B
  apply Function.Embedding.ext
  rintro (i|i)
  · exact (ea i).trans (gb i).symm
  exact exts i

def homes (x : Core k) (u : Fin q → Tape k) :=
  univ.filter fun i => (routeOf k (u i).1).site 44 = (routeOf k x).site 44

theorem center_eq (x : Core k) (u : Fin q → Tape k) (t : Trials (Fin q))
    (eq : (drawAll k _ t).1 = Reference.cores u x) :
    centers k t = homes k x u := by
  ext i
  simp only [centers,homes,mem_filter,mem_univ,true_and]
  have hr : (Reentry.draw k (t (.inl ()))).1 = x := congrFun eq (.inl ())
  have hu : (Reentry.draw k (t (.inr i))).1 = (u i).1 := congrFun eq (.inr i)
  rw [← hr,← hu,drawSite k _ 44 le_rfl,drawSite k _ 44 le_rfl] <;> rfl
end Recovery

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Recovery.image_eq
#print axioms MarkerTerms.Paid.Recovery.key_eq
#print axioms MarkerTerms.Paid.Recovery.center_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
