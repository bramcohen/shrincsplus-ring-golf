import Uniform2754ChainRepairPhysicalRollingPrice
import Uniform2754ChainRepairPhysicalTerminalChart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

/-! The `paid` argument of `Forest.Physical.CarrierBridge.transfer` for one cell.

`rollingPrice` is applied with three generic choices.

* `bs := datesFrom s`, the dates `s, s+4, …, 32`, so `dates` follows from `s%4=0` and `s≤36`.
* `E := endTariff`, the terminal tariff `table8` clipped below at zero. Then `tbl` and `pos`
  hold by `le_max_left` and `le_max_right`. `atEnd` reduces through `finalPrice` to the
  terminal comparison `pay` on the census `terminal k h`.
* `A := startSet H`, the lanes whose centered labels are exactly the hot lanes. This
  discharges `start` and is the smallest admissible start set.

What remains explicit is the physical set-up of the shape (`h`, `hq`, `vr`, `ok`, `initial`,
`hot`) and the numerical rolling data (`nn`, `pay`, `accept`, `step`). The stopped carrier
changes only the multiplicity of an ordered shape, from `n·2^j` to `n`, so it uses the same
rolling table and step menus as the common calculation. -/

namespace Coins.Account.CarrierPaid
open Rolling Colors
variable {n : ℕ}

/-- The dates `s, s+4, …` of a run of `k` rolling blocks. -/
def datesRun : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,s => s :: datesRun k (s+4)

/-- The block dates from `s` through 32. -/
def datesFrom (s : ℕ) : List ℕ := datesRun ((36-s)/4) s

theorem runCalendar : ∀ k s : ℕ,s+4*k=36 → calendar s (datesRun k s)
  | 0,s,h => by rw [datesRun,calendar];omega
  | k+1,s,h => by
    rw [datesRun,calendar]
    exact ⟨rfl,by omega,runCalendar k (s+4) (by omega)⟩

theorem calendarFrom {s : ℕ} (h4 : s%4=0) (hs : s≤36) : calendar s (datesFrom s) :=
  runCalendar _ _ (by omega)

theorem runMem : ∀ {k s d : ℕ},d∈datesRun k s → s≤d ∧ d<s+4*k ∧ d%4=s%4
  | 0,s,d,m => by simp [datesRun] at m
  | k+1,s,d,m => by
    rw [datesRun] at m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have := runMem m
      omega

/-- Every date of `datesFrom s` is an aligned block date from `s` through 32. -/
theorem datesFromMem {s d : ℕ} (h4 : s%4=0) (hs : s≤36) (m : d∈datesFrom s) :
    s≤d ∧ d+4≤36 ∧ d%4=0 := by
  have := runMem m
  omega

/-- The lanes whose centered labels are exactly the hot lanes. -/
def startSet (H : Fin n → Bool) : Finset (Lanes n) :=
  (Fintype.piFinset fun _ => ({.centered,.a,.b,.c,.d,.none} : Finset Lane)).filter
    fun a => ∀ i,a i=.centered ↔ H i=true

theorem startMem (H : Fin n → Bool) (a : Lanes n) (h : ∀ i,a i=.centered ↔ H i=true) :
    a∈startSet H := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,h⟩
  cases a i <;> simp

/-- The terminal tariff, clipped below at zero. -/
def endTariff (k h : ℕ) : ℚ := Max.max (table8 k h) 0

theorem tariffEnd {T : ℕ → Table} (nn : ∀ d,good (T d))
    (pay : ∀ k h,k+h≤n → table8 k h ≤ (h.factorial:ℚ)*T 36 (Rolling.terminal k h))
    (t : Teams n) : t.cost endTariff ≤ rescale T 36 t.final :=
  finalPrice t endTariff T fun k h l =>
    _root_.max_le (pay k h l) (mul_nonneg (Nat.cast_nonneg _) (nn 36 _))

/-- The right side of `rollingPrice` with the start set `startSet H`. -/
def rateOf (S : Fin n → Finset Seed) (C : Tape → Fin n → Account) (H : Fin n → Bool)
    (s : ℕ) (T : ℕ → Table) : ℚ :=
  avg (fun t => ∑ a∈startSet H,starter S (C t) s a * rescale T s a)

/-- `rollingPrice` for one shape with `dates`, `tbl`, `pos`, `atEnd` and `start` discharged. -/
theorem paidOne {T : ℕ → Table} {L : ℕ → Rolling.Step} {S : Fin n → Finset Seed}
    {s B q f : ℕ} (h : B≤44) (h4 : s%4=0) (hs : s≤36)
    (hq : n≤q) (vr : Wave.valid q f) (D : Finset (Teams n)) (ok : ∀ i,stable (S i))
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i)
    (g : ℕ) (M : Policies) (nn : ∀ d,good (T d))
    (pay : ∀ k h,k+h≤n → table8 k h ≤ (h.factorial:ℚ)*T 36 (Rolling.terminal k h))
    (accept : ∀ d∈datesFrom s,Colors.accepts (n:=n) g q f d M (L d))
    (step : ∀ d∈datesFrom s,∀ a,Rolling.roll (L d) (T (d+4)) a ≤ T d a) :
    wholeMean S (fun z => Contacts.Masks.ind (allEvent D s B q f (datesFrom s) H z)) ≤
      rateOf S C H s T :=
  rollingPrice (E:=endTariff) (T:=T) (L:=L) h (calendarFrom h4 hs) hq vr D
    (fun _ => _root_.le_max_left _ _) (fun _ => _root_.le_max_right _ _) ok H C initial hot g M
    nn (tariffEnd nn pay) accept step (startSet H) (startMem H)

/-- The `paid` argument of `CarrierBridge.transfer` with `P i z := allEvent (D i) s (B i) q f
    (datesFrom s) (H i) z` and `rate i := rateOf (S i) (C i) (H i) s T`. The table `T`, the
    step menus `L` and the parameters `s q f g M` are shared by all shapes of the cell. -/
theorem paidOf {p : ℕ} {J : Type} {T : ℕ → Table} {L : ℕ → Rolling.Step} {s q f : ℕ}
    (S : J → Fin p → Finset Seed) (D : J → Finset (Teams p)) (H : J → Fin p → Bool)
    (C : J → Tape → Fin p → Account) (B : J → ℕ)
    (h : ∀ i,B i≤44) (h4 : s%4=0) (hs : s≤36) (hq : p≤q) (vr : Wave.valid q f)
    (ok : ∀ i l,stable (S i l))
    (initial : ∀ i t l,ready (goal (B i) t) s (S i l) (C i t l))
    (hot : ∀ i t l,(C i t l).hot=H i l)
    (g : ℕ) (M : Policies) (nn : ∀ d,good (T d))
    (pay : ∀ k h,k+h≤p → table8 k h ≤ (h.factorial:ℚ)*T 36 (Rolling.terminal k h))
    (accept : ∀ d∈datesFrom s,Colors.accepts (n:=p) g q f d M (L d))
    (step : ∀ d∈datesFrom s,∀ a,Rolling.roll (L d) (T (d+4)) a ≤ T d a) (i : J) :
    wholeMean (S i) (fun z => Contacts.Masks.ind (allEvent (D i) s (B i) q f (datesFrom s) (H i) z)) ≤
      rateOf (S i) (C i) (H i) s T :=
  paidOne (h i) h4 hs hq vr (D i) (ok i) (H i) (C i) (initial i) (hot i) g M nn pay accept step

#print axioms calendarFrom
#print axioms datesFromMem
#print axioms paidOf
end Coins.Account.CarrierPaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
