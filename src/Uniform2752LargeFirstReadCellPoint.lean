import Uniform2752LargeFirstReadMenuTransfer
import Uniform2752LargeFirstReadPointMenu
import Uniform2752InteriorBandActualBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
namespace Board

def cellPoint (w : Path) (s : ℕ) (k : Key) := tipKey w s (k.1.val,k.2.val)

theorem cellPoint_injective (w : Path) (s : ℕ) : Function.Injective (cellPoint w s) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have same : s+2+i.val = s+2+j.val := congrArg Prod.fst eq
  obtain rfl := Fin.ext (Nat.add_left_cancel same)
  have hit : markerSite w s i.val x.val = markerSite w s i.val y.val := congrArg Prod.snd eq
  have m : x.val ≡ y.val [MOD 2049] :=
    Nat.ModEq.add_left_cancel' (outerChild w s * 2^i.val + 1024) hit
  unfold Nat.ModEq at m
  rw [Nat.mod_eq_of_lt (by omega : x.val < 2049),Nat.mod_eq_of_lt (by omega : y.val < 2049)] at m
  rw [Fin.ext m]

theorem cellPoint_sep (w : Path) (s : ℕ) (k : Key) :
    cellPoint w s k ≠ (s,siteD w s) ∧ cellPoint w s k ≠ (s+1,siteO w s) := by
  simp only [cellPoint,tipKey,ne_eq,Prod.mk.injEq]
  omega

theorem shape_size (J : Finset Key) : (∑ i, Later.shape id J i) = J.card := by
  have h := sum_fiberwise_of_maps_to (s := J)
    (fun x _ => mem_univ (kind x)) (fun _ => (1 : ℕ))
  simpa [Later.shape,Later.counts,Later.part] using h

#print axioms cellPoint_injective
#print axioms cellPoint_sep
#print axioms shape_size
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
