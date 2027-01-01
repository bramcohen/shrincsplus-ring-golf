import Uniform2752LargeFirstReadTransportStart
import Uniform2752LargeFirstReadCellPoint
import Uniform2752LargeSweepIncoming

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Columns Contacts.Sieve.Columns.Fanout Retained
namespace Board

open _root_.Short2755.Primary.RootGame.Alias29.Geometry (same size)
open Fanout Donor

theorem fiber_reach {x n y : ℕ} (h : (fiber x n y).Nonempty) :
    Geometry.reaches x n y := by
  obtain ⟨u,hu⟩ := h
  have eq := (mem_filter.mp hu).2
  unfold endpoint at eq
  refine ⟨encode n u,Int.natCast_nonneg _,?_,?_⟩
  · unfold size
    exact_mod_cast small n u
  unfold same size
  rw [mul_comm]
  have sameN : (x*2^n+encode n u)%2049 = y%2049 := by rw [← eq,Nat.mod_mod]
  exact_mod_cast sameN

theorem cell_origin (w : Path) (s : ℕ) (k : Key) :
    same (cellPoint w s k).2
      (size k.1.val * (4*(w.site s).val + 3*(!w.dir s).toNat) + 1024 + k.2.val) := by
  let a := 4*(w.site s).val + 3*(!w.dir s).toNat
  have outer : outerChild w s = a % 2049 := by
    unfold a outerChild
    cases w.dir s <;> rfl
  have eq : (cellPoint w s k).2 % 2049 = (2^k.1.val * a + 1024 + k.2.val) % 2049 := by
    change markerSite w s k.1.val k.2.val % 2049 = _
    rw [markerSite,Nat.mod_mod,outer,mul_comm (a % 2049)]
    exact ((Nat.ModEq.refl _).mul (Nat.mod_mod a 2049 : a % 2049 ≡ a [MOD 2049])).add_right
      1024 |>.add_right k.2.val
  unfold same size
  unfold a at eq
  exact_mod_cast eq

#print axioms fiber_reach
#print axioms cell_origin
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
