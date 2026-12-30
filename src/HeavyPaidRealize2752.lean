import HeavyPaidPrice2752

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

variable (s : Source q) (l : Timeline) (N : Fin 5) (d : Fin N.val → ↥shifts)
  (x : Core k) (f a : Setting) (v : Data)

def masks (y : History l f) (z : Fin 11) :=
  common (strict z) (y z).1 (Reference.word k x z) (y z).2

variable (u : Index k l N q) (h : Reference q k j l f) (p : Orders l f) (y : History l f)

structure Realized (t : Trials (Fin q)) : Prop where
  residual : ∃ p' : Rest k q,
    t ∈ GuardPower.Exchange.fibre k d u.2.1 (Reference.cores u.1 x) p'.1 p'.2.1
      (Sum.elim (fun _ => p'.2.2) (fun i => (u.1 i).2))
  good : matchesAt s k j l t u.2.2
  ok : ∀ z, (y z).2 ∈ pool v k z (l z) (f z) (Reference.word k x z)
  observed : ∀ z i, Observed k (unpack q t).1 (unpack q t).2 z (h.listing.names p z i)
    (Reference.word k x z) ((y z).2 i)
  mask_eq : masks k l x f y = Meeting.actual k (unpack q t).1 (unpack q t).2

theorem realizes (H : Refers k j l N x f u h)
    (pass : success l f (Reference.word k x) k u.1 h.listing (validAt s k j l N d x u) p y) :
    ∃ t, Realized k j s l N d x f v u h p y t := by
  obtain ⟨p',⟨t,ht,matchAt⟩,tr⟩ := pass
  have ha : (drawAll k _ t).1 = Reference.cores u.1 x := (mem_filter.mp ht).2.1
  have hy : (drawAll k _ t).2.1 = p'.1 := (mem_filter.mp ht).2.2.1
  have acc := fun z => h.accepted z p H ha hy tr v matchAt.2.1 matchAt.2.2.1
  exact ⟨t,⟨p',ht⟩,matchAt,fun z => (acc z).1,
    fun z => h.observed z p H ha hy tr,funext fun z => (acc z).2⟩

theorem price_eq (H : Refers k j l N x f u h)
    (gate : ∀ A r, s.gate j A r → Meeting.blocked k A r j)
    (pass : success l f (Reference.word k x) k u.1 h.listing (validAt s k j l N d x u) p y) :
    price v k j l f a (Reference.word k x) y =
      (∏ t ∈ before j a (masks k l x f y), unitRate v t) *
      (∏ t ∈ afterSet j a (masks k l x f y), unitRate v t) := by
  obtain ⟨p',⟨t,ht,good⟩,tr⟩ := pass
  have ha : (drawAll k _ t).1 = Reference.cores u.1 x := (mem_filter.mp ht).2.1
  have hy : (drawAll k _ t).2.1 = p'.1 := (mem_filter.mp ht).2.2.1
  obtain ⟨g,ok,eq,_⟩ := good
  have em : masks k l x f y = Meeting.actual k (unpack q t).1 (unpack q t).2 :=
    funext fun z => (h.accepted z p H ha hy tr v ok eq).2
  rw [partition,em,product]
  exact prod_congr rfl fun z _ => h.pay_eq z p H ha hy tr v (a z) ok eq (gate _ _ g)
end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.realizes
#print axioms MarkerTerms.Paid.price_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
