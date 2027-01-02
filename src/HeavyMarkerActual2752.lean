import HeavyMarkerWitness2752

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

open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (s : Source q) (k : Fin 3) (j e : ℕ) (b : Bool) (l : Timeline)
  (D : Finset (List Arc)) (n c : List Arc → ℕ)
  (N : Fin 5) (d : Fin N.val → ↥shifts) (x : Core k)
variable (f a : Setting) (v : Data) (u : Index k l N q)

def productAt (A : Bucket q) (r : Ticket) :=
  ∏ z : Fin 11,
    let M := Meeting.actual k A r z
    ∏ i ∈ (a z).elim M M.erase, if time z i = j then 1 else (v.miss (time z i) : ℚ) / 2^88

theorem actual (h : Reference q k j l f) (H : Refers k j l N x f u h)
    (gate : ∀ A r, s.gate j A r → Meeting.blocked k A r j)
    (p : Orders l f) (y : History l f)
    (pass : success l f (Reference.word k x) k u.1 h.listing (validAt s k j l N d x u) p y) :
    ∃ (t : Trials (Fin q)) (p' : Rest k q),
      t ∈ GuardPower.Exchange.fibre k d u.2.1 (Reference.cores u.1 x) p'.1 p'.2.1
        (Sum.elim (fun _ => p'.2.2) (fun i => (u.1 i).2)) ∧
      matchesAt s k j l t u.2.2 ∧
      (∀ z, (y z).2 ∈ pool v k z (l z) (f z) (Reference.word k x z)) ∧
      (∀ z i, Observed k (unpack q t).1 (unpack q t).2 z (h.listing.names p z i)
        (Reference.word k x z) ((y z).2 i)) ∧
      price v k j l f a (Reference.word k x) y = productAt k j a v (unpack q t).1 (unpack q t).2 := by
  obtain ⟨p',⟨t,ht,matchAt⟩,tr⟩ := pass
  have ha : (drawAll k _ t).1 = Reference.cores u.1 x := (mem_filter.mp ht).2.1
  have hy : (drawAll k _ t).2.1 = p'.1 := (mem_filter.mp ht).2.2.1
  have data := matchAt
  obtain ⟨g,ok,eq,_⟩ := data
  refine ⟨t,p',ht,matchAt,fun z => (h.accepted z p H ha hy tr v ok eq).1,
    fun z => h.observed z p H ha hy tr,?_⟩
  exact prod_congr rfl fun z _ => h.pay_eq z p H ha hy tr v (a z) ok eq (gate _ _ g)

end MarkerTerms

#print axioms MarkerTerms.actual
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
