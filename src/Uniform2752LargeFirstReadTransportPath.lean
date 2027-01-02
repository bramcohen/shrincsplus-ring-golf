import Uniform2752LargeFirstReadTransportStart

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

theorem wire_path (w : Path) (v : Interval) (g : Bool)
    (A : ℕ → Prices) (zero : ∀ n ∈ Ico 10 14, v.start < n → ∀ i, A n i = 0) :
    ∃ code pair, Fanout.joint A g ((wireTarget w).relative v.start v.src) =
      Fanout.joint A g (Fanout.path ((wireTarget w).start v.start v.src) code pair) := by
  let W := wireTarget w
  let z := W.start v.start v.src
  obtain ⟨code,pair,steps⟩ := W.joint v.start v.src
  obtain ⟨p,eq⟩ : ∃ p, W.relative v.start v.src 9 = Fanout.path z code p 9 := by
    rcases pair with a|b
    · exact ⟨false,a⟩
    exact ⟨true,b⟩
  refine ⟨code,p,?_⟩
  change Fanout.joint A g (W.relative v.start v.src) = Fanout.joint A g (Fanout.path z code p)
  unfold Fanout.joint
  rw [eq]
  refine congrArg (_ + ·) (sum_congr rfl fun n hn => ?_)
  by_cases skip : v.start < n
  · have vanish : ∀ i : Fin 8, A n ⟨2+i.val,by omega⟩ = 0 := fun i => zero n hn skip _
    rw [vanishes vanish,vanishes vanish]
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  have atN := steps (n-10) (by omega) (by omega)
  rw [show 10+(n-10) = n by omega] at atN
  rw [Fanout.path,if_neg (by omega : n ≠ 9)]
  exact congrArg (Fanout.linear (A n) n) atN

theorem wire_bound (w : Path) (v : Interval) (g : Bool)
    (dest : Reads.target w v g) (lo : 9 ≤ v.start) (e j : ℕ) (b : Bool) (l f : ℕ) :
    (∑ n ∈ lags g, gross (pricesAt (wireRows e j b v.start l f) (2^25) n)
      g n ((wireTarget w).relative v.start v.src n)) ≤
      (wireCost e j b v.start l f g : ℚ) / 2^25 := by
  let rs := wireRows e j b v.start l f
  have bounds := bounds_of_rows (wire_full e j b v.start l f) g (2^25)
  have off : ∀ n ∈ Ico 10 14, v.start < n → ∀ i, pricesAt rs (2^25) n i = 0 := by
    intro n hn lt i
    obtain ⟨a,c⟩ := mem_Ico.mp hn
    rw [wire_value e j b v.start l f n (by omega) (by omega)]
    exact if_neg fun h => lt.not_ge h.1
  obtain ⟨code,pair,eq⟩ := wire_path w v g _ off
  have hit := bounds.short _ (wire_start w v g dest lo) code pair
  have total := transport_eq rs g (2^25)
  push_cast at total
  refine (path_bound _ _ _ _ _ (eq.le.trans hit) ?_).trans total.le
  intro n hn
  exact bounds.long n hn _ (Int.emod_nonneg _ (by decide))
    (by unfold Contacts.Sieve.Columns.Target.relative; omega)

#print axioms wire_path
#print axioms wire_bound
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
