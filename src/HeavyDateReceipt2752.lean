import HeavyPricePositive2752
import HeavyFinalCheck2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
namespace JointPrice
open LargePort
variable {n : ℕ} {p : Fin 44}
open _root_.Uniform2752.Heavy.Final

/-- A directed upper certificate for a single installed date.
N and Y are joint full and retained census entries in 256-bit units. -/
structure Receipt (k : Fin 3) (n : ℕ) (p : Fin 44) (hn : 0 < n) where
  N : Cell n → ℚ
  Y : Cell n → ℚ
  E : ℚ
  top : ℕ → ℚ
  bills : Fin 9 → Bill
  full : ∀ z : Cell n, 2^256 * mass k hn p.isLt z.val ≤ N z
  sub : ∀ z, Y z ≤ N z
  loss : (∑ z, (N z - Y z)) ≤ 2 * E
  high : ∀ d ∈ degrees p n, ∀ z : Cell n, price p n d z.val ≤ top d
  pos : ∀ d ∈ degrees p n, 0 ≤ top d
  eval : ∀ i, groups (degrees p n)
    (moment Y (fun d z => price p n d z.val) top (W k n) E) i * (bills i).den ≤ (bills i).num
  checked : verify (dateCap k n p.val) bills = true

theorem Receipt.bound {k : Fin 3} {hn : 0 < n} (r : Receipt k n p hn) (lo : 36 ≤ p.val) :
    W k n * prob n (deepAt p.val k n) ≤ dateCap k n p.val :=
  _root_.Uniform2752.Heavy.Final.close (degrees p n) r.N r.Y
    (fun z => mass k hn p.isLt z.val) (fun d z => price p n d z.val) r.top (W k n) r.E _
    (W_nonneg k n) (physical_joint k hn lo) r.full r.sub r.loss (fun d _ z => price_nn p n d z.val)
    r.high r.pos r.bills r.eval r.checked

theorem final_of_receipts
    (paid : ∀ k : Fin 3, ∀ u : Fin 17, ∀ t : Fin 8,
      Nonempty (Receipt k (u.val+29) ⟨t.val+36,by omega⟩ (by omega))) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j := by
  apply final_iff.mpr
  intro k u t
  rw [← late_exact _ _ _ (by omega)]
  obtain ⟨r⟩ := paid k u t
  exact r.bound (by dsimp; omega)

#print axioms Receipt.bound
#print axioms final_of_receipts
end JointPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
