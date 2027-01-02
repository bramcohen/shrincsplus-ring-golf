import HeavyMarkerAligned2752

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

open Target.Owners
variable {q : ℕ} {k : Fin 3} {j : ℕ} {l : Timeline} {f : Setting}

namespace Reference
variable (h : Reference q k j l f) (z : Fin 11) (p : Orders l f)

open GuardPower.Exchange
variable {A : Fin q → Tape k} {x : Core k} (H : h.OnTapes A x)
  {u : Trials (Fin q)} {p' : Rest k q} {y : History l f}
  (ha : (drawAll k _ u).1 = cores A x) (hy : (drawAll k _ u).2.1 = p'.1)
  (tr : tracks l f (word k x) (view l f k A (h.listing.names p) (h.listing.start p) p') y)
include H ha hy tr

theorem pay_eq (v : Data) (free : Option (Fin 4))
    (ok : allowed (physical k q) (unpack q u).1 (unpack q u).2)
    (eq : physicalPath k (unpack q u).1 (unpack q u).2 j = l)
    (g : Meeting.blocked k (unpack q u).1 (unpack q u).2 j) :
    fee v k j z (l z) (f z) free (word k x z) (y z) =
      let M := Meeting.actual k (unpack q u).1 (unpack q u).2 z
      ∏ i ∈ free.elim M M.erase, if time z i = j then 1 else (v.miss (time z i) : ℚ) / 2^88 := by
  have a := h.accepted z p H ha hy tr v ok eq
  have e := Meeting.toll_eq k _ _ z j g v free
  rw [eq] at e
  rw [fee,if_pos ⟨h.valid_entry z v,a.1⟩,a.2]
  exact e

end Reference

end MarkerTerms

#print axioms MarkerTerms.Reference.pay_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
