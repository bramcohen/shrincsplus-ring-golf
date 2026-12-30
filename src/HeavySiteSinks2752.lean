import HeavySiteFinal2752
import HeavyRootBook2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Ledger
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.MarkerTerms.NearArc
open Uniform2752InteriorBandRates
variable (I : Uniform2752InteriorBandRates.Inputs) (s : ℕ) (z : Bool)

open BandSites Uniform2752InteriorBandTransport
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Heavy.Middle
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open MiddleBook.WordTariff MiddleBook.WordTariff.Histories

variable (K : Uniform2752InteriorBandRates.Consts) (A : Vectors I.j)
  (L : Layout X) (D : X → ℕ) {q : ℕ} (k : Fin 3) (a : Batch.Bucket q)
  (r : Ticket) (v : Data) (f : Setting)

def basis (x : X) := nonhead I (L.atSite x).role.date (decide ((L.atSite x).role = .guard)) (D x)

def upper (x : X) : ℚ :=
  max 0 ((quote I K A k a r (L.atSite x).role - D x) / 2048)

theorem guard_sink {G : ℚ} (nn : 0 ≤ G) (bd : quote I K A k a r .guard ≤ G)
    (x : X) (hx : (L.atSite x).role = .guard) :
    upper I K A L D k a r x ≤ G/2048 := by
  rw [upper,hx]
  exact max_le (by positivity) (div_le_div_of_nonneg_right
    ((sub_le_self _ (Nat.cast_nonneg _)).trans bd) (by norm_num))

def Arrivals :=
  ∀ (z : Fin 11) (i : Fin 4) (t : Slot), t.val = time z i →
    quote I K A k a r (.arrival t) * 32 ≤
      v.arrival (group (MiddleBook.flag k a r I.j z.val)) (time z i)

theorem arrival_sink (bd : Arrivals I K A k a r v) (x : X) (z : Fin 11) (h : ℕ)
    (hx : ∃ i t, (L.atSite x).role = .arrival t ∧ t.val = time z i)
    (ded : D x = (plan v k (physicalPath k a r I.j) f z).incoming + h) :
    upper I K A L D k a r x ≤
      (((plan v k (physicalPath k a r I.j) f z).slots -
        (plan v k (physicalPath k a r I.j) f z).incoming - h : ℕ) : ℚ)/2048 := by
  obtain ⟨i,t,role,e⟩ := hx
  have caple := cap_bound v z (MiddleBook.flag k a r I.j z.val) i
  have bound := bd z i t e
  have le : quote I K A k a r (.arrival t) ≤
      ((plan v k (physicalPath k a r I.j) f z).slots : ℚ) := by
    change _ ≤ (cap v z (MiddleBook.flag k a r I.j z.val) : ℚ)
    have up := (Nat.cast_le (α := ℚ)).mpr caple
    push_cast at up
    linarith only [bound,up]
  rw [upper,role,Nat.sub_sub,← ded]
  exact max_le (by positivity) (Ledger.round le_rfl le)
end Ledger

#print axioms Ledger.guard_sink
#print axioms Ledger.arrival_sink
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
