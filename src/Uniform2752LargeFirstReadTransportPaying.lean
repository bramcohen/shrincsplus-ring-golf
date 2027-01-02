import Uniform2752LargeFirstReadTransportStart
import Uniform2752LargeFirstReadCellPoint
import Uniform2752LargeSweepIncoming
import Uniform2752LargeFirstReadPhysicalPort
import Uniform2752RetainedPrefixLeg
import Uniform2752RetainedPrefixWitness
import Uniform2752LargeFirstReadMenuDensity
import Uniform2752LargeFirstReadPaidSum
import Uniform2752LargeFirstReadMenuQuote
import Uniform2752LargeFirstReadTransportPath
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Columns Contacts.Sieve.Columns.Fanout Retained
namespace Board

open Donor Fanout
open Contacts.BandSites (directRate outerRate)

theorem scaled_delta (d : Leg) (nz : d.delta ≠ 0) :
    2048 * d.delta = (2 : ℚ)^(11-d.lag) - 1 := by
  have pos : 1 ≤ (2 : ℕ)^(11-d.lag) := Nat.one_le_pow _ _ (by decide)
  rw [d.exact_charge nz,lagCharge,Nat.cast_sub pos]
  push_cast
  ring

theorem direct_delta (d : Leg) (g : Bool) (n : ℕ) (lag : d.lag = n)
    (lo : (if g then 9 else 10 : ℕ) ≤ n) : 2048 * d.delta ≤ directRate g n := by
  by_cases nz : d.delta = 0
  · rw [nz,mul_zero]
    unfold directRate
    split_ifs <;> norm_num
  have hi : n ≤ 10 := by
    have edge := (d.support nz).2.1
    unfold Leg.lag at lag
    omega
  rw [scaled_delta d nz,lag]
  cases g <;> simp only [Bool.false_eq_true,if_false,if_true] at lo <;>
    interval_cases n <;> norm_num [directRate]

theorem outer_delta (d : Leg) (g : Bool) (n : ℕ) (lag : d.lag = n-1)
    (lo : (if g then 9 else 10 : ℕ) ≤ n) : 2048 * d.delta ≤ outerRate g n := by
  by_cases nz : d.delta = 0
  · rw [nz,mul_zero]
    unfold outerRate
    split_ifs <;> norm_num
  have hi : n ≤ 11 := by
    have edge := (d.support nz).2.1
    unfold Leg.lag at lag
    omega
  rw [scaled_delta d nz,lag]
  cases g <;> simp only [Bool.false_eq_true,if_false,if_true] at lo <;>
    interval_cases n <;> norm_num [outerRate]

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Columns Contacts.Sieve.Columns.Fanout Retained
namespace Board

open Donor Fanout

def pointLeg (v : Interval) (y : ℕ × ℕ) := leg (atPoint y.1 y.2) v

theorem cell_delta (w : Path) (v : Interval) (s : ℕ) (k : Key)
    (valid : k ∈ Refresh.retainedPool s) :
    2048 * (pointLeg v (cellPoint w s k)).delta ≤
      Fanout.entry (v.start-s) ((wireTarget w).relative v.start v.src (v.start-s)) k := by
  let d := pointLeg v (cellPoint w s k)
  by_cases nz : d.delta = 0
  · change 2048 * d.delta ≤ _
    rw [nz,mul_zero]
    exact entry_nonneg ..
  obtain ⟨a,b,h⟩ := d.support nz
  change s+2+k.1.val < v.start at a
  change v.start ≤ s+2+k.1.val+10 at b
  have lag : d.lag = v.start-(s+2+k.1.val) := rfl
  have reach : Geometry.reaches (cellPoint w s k).2 d.lag v.src := fiber_reach h
  have hit := Fanout.reachable reach (cell_origin w s k)
  have loc : Fanout.hit d.lag k.2.val ((wireTarget w).relative v.start v.src (v.start-s)) := by
    unfold Contacts.Sieve.Columns.Target.relative
    rw [show v.start-(v.start-s) = s by omega,
      show v.start-s-2 = k.1.val + d.lag by omega]
    exact hit
  have ok : k.2.val ≤ 2^k.1.val := (mem_filter.mp valid).2.1
  change 2048 * d.delta ≤ _
  rw [scaled_delta d nz,Fanout.entry]
  rw [show v.start-s-(k.1.val+2) = d.lag by omega,
    if_pos ⟨ok,by omega,by omega,loc⟩]

theorem port_delta (w : Path) (v : Interval) (s : ℕ) (g : Bool)
    (lo : (if g then 9 else 10 : ℕ) ≤ v.start-s) (p : Port) (hp : openPort s p) :
    2048 * (pointLeg v (portPoint w s p)).delta ≤
      Fanout.factor g (v.start-s) ((wireTarget w).relative v.start v.src (v.start-s)) p := by
  rcases p with (_|_)|k
  · exact direct_delta (pointLeg v (portPoint w s (.inl false))) g (v.start-s) rfl lo
  · refine outer_delta (pointLeg v (portPoint w s (.inl true))) g (v.start-s) ?_ lo
    change v.start-(s+1) = v.start-s-1
    omega
  exact cell_delta w v s k hp

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Columns Contacts.Sieve.Columns.Fanout Retained
namespace Board

open Fanout Uniform2752InteriorBandTariff

theorem offer_bound (w : Path) (j : ℕ) (T : ℕ → Terms) (A : ℕ → Prices)
    (v : Interval) (s : ℕ) (g : Bool) (hi : s < 36) (reach : reaches s g v)
    (nn : ∀ i, 0 ≤ A s i) :
    offer (menuDomain w j T) (density w j T A) v s ≤
      gross (A s) g (v.start-s) ((wireTarget w).relative v.start v.src (v.start-s)) := by
  have lo : (if g then 9 else 10 : ℕ) ≤ v.start-s := by
    have h := reach.1
    omega
  unfold offer
  simp only [menuDomain,if_pos hi,increment,density]
  change 2048 * (∑ y ∈ portSet w s, portPrice w s (A s) y * (pointLeg v y).delta) ≤ _
  rw [port_sum w s (A s) (fun y => (pointLeg v y).delta),mul_sum,gross_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (openPort s) univ)
    (fun p _ _ => mul_nonneg (nn _) (Fanout.nonneg _ _ _ p)))
  refine sum_le_sum fun p hp => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (port_delta w v s g lo p (mem_filter.mp hp).2) (nn _)

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Columns Contacts.Sieve.Columns.Fanout Retained
namespace Board

open Fanout
variable {j l f s : ℕ} {g : Bool} {v : Interval}

theorem paying_info (h : s ∈ paying j l f g v) :
    s ≤ v.start ∧ v.start-s ∈ lags g ∧ wireActive j v.start l f (v.start-s) := by
  obtain ⟨_,ne,inc,low,high⟩ := mem_filter.mp h
  have le : s ≤ v.start := by omega
  refine ⟨le,mem_Ico.mpr ⟨by omega,by omega⟩,Nat.sub_le _ _,?_⟩
  rw [Nat.sub_sub_self le]
  exact ⟨ne,inc⟩

theorem paying_prices (e : ℕ) (b : Bool) (h : s ∈ paying j l f g v) :
    pricesAt (wireRows e j b v.start l f) (2^25) (v.start-s) = tenPrices e j b s := by
  obtain ⟨le,lag,ok⟩ := paying_info h
  obtain ⟨lo,hi⟩ := mem_Ico.mp lag
  funext i
  rw [wire_value _ _ _ _ _ _ _ (by split at lo <;> omega) hi,if_pos ok,Nat.sub_sub_self le]
  rfl

theorem paying_injective (j l f : ℕ) (g : Bool) (v : Interval) :
    Set.InjOn (fun s => v.start-s) (paying j l f g v) := by
  intro x hx y hy eq
  have a := (paying_info hx).1
  have b := (paying_info hy).1
  dsimp only at eq
  omega

theorem wire_positive (e j : ℕ) (b : Bool) (t l f n : ℕ) (i : Fin 10) :
    0 ≤ pricesAt (wireRows e j b t l f) (2^25) n i := by
  unfold pricesAt vector
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
