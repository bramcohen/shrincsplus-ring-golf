import Uniform2754HighLoadCarrierPaid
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

/-! The rolling table of `paidOf` built by backward rolling, which discharges `nn`, `pay`
and `step`.

* `endTable` is the terminal table at date 36: on a terminal census `⟨k,0,h,0,0⟩` it is
  `endTariff k h / h!`, and it is 0 on every other census.
* `rolled L d` is `endTable` for `d ≥ 36` and `roll (L d) (rolled L (d+4))` for `d < 36`.
  Off the calendar (a date not a multiple of 4) the same recursion is used. Those values are
  never read by `paidOf`, and they are nonnegative like every other value.

`step` holds with equality on every block date of `datesFrom s`. `nn` follows from
`endTariff ≥ 0` and from `roll` keeping tables nonnegative (`entryNN`). `pay` holds with
equality `h! * rolled L 36 (terminal k h) = endTariff k h` (`terminalExact`), because
`terminal k h` has `centers = k` and `b = h`, the same fields `endTable` reads. -/

namespace Coins.Account.CarrierRolled
open Rolling Colors CarrierPaid

/-- The terminal table: `endTariff centers b / b!` on terminal censuses, 0 elsewhere. -/
def endTable : Table := fun c =>
  if c = Rolling.terminal c.centers c.b then endTariff c.centers c.b / (c.b.factorial:ℚ) else 0

/-- Backward rolling from date 36 with the step menus `L`. -/
def rolled (L : ℕ → Rolling.Step) (d : ℕ) : Table :=
  if h : 36 ≤ d then endTable else Rolling.roll (L d) (rolled L (d+4))
termination_by 36-d

theorem rolledEnd (L : ℕ → Rolling.Step) : rolled L 36 = endTable := by
  rw [rolled,dif_pos le_rfl]

theorem rolledStep (L : ℕ → Rolling.Step) {d : ℕ} (h : d<36) :
    rolled L d = Rolling.roll (L d) (rolled L (d+4)) := by
  rw [rolled,dif_neg (by omega)]

/-- The terminal census carries `k` centers and `h` marked lanes. -/
theorem terminalFields (k h : ℕ) :
    (Rolling.terminal k h).centers=k ∧ (Rolling.terminal k h).b=h ∧
      Rolling.terminal (Rolling.terminal k h).centers (Rolling.terminal k h).b=Rolling.terminal k h :=
  ⟨rfl,rfl,rfl⟩

/-- The factorial normalization at the terminal boundary, exactly. -/
theorem terminalExact (L : ℕ → Rolling.Step) (k h : ℕ) :
    (h.factorial:ℚ)*rolled L 36 (Rolling.terminal k h) = endTariff k h := by
  have f : (h.factorial:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  rw [rolledEnd]
  show (h.factorial:ℚ)*(if Rolling.terminal k h=Rolling.terminal k h then
      endTariff k h/(h.factorial:ℚ) else 0)=endTariff k h
  rw [if_pos rfl,mul_div_cancel₀ _ f]

theorem rolledPay (L : ℕ → Rolling.Step) (k h : ℕ) :
    table8 k h ≤ (h.factorial:ℚ)*rolled L 36 (Rolling.terminal k h) := by
  rw [terminalExact]
  exact _root_.le_max_left _ _

theorem endGood : good endTable := by
  intro c
  unfold endTable
  split
  · exact div_nonneg (_root_.le_max_right _ _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- `roll` keeps tables nonnegative. -/
theorem rollGood (S : Rolling.Step) {T : Table} (g : good T) : good (Rolling.roll S T) := by
  intro z
  unfold Rolling.roll
  exact Finset.sum_nonneg fun p m => mul_nonneg (g p) (entryNN S m z)

theorem rolledGoodBelow (L : ℕ → Rolling.Step) : ∀ k d : ℕ,36-d≤k → good (rolled L d) := by
  intro k
  induction k with
  | zero =>
    intro d h
    rw [rolled,dif_pos (by omega)]
    exact endGood
  | succ k ih =>
    intro d h
    by_cases e : 36≤d
    · rw [rolled,dif_pos e]
      exact endGood
    · rw [rolled,dif_neg e]
      exact rollGood _ (ih (d+4) (by omega))

theorem rolledGood (L : ℕ → Rolling.Step) (d : ℕ) : good (rolled L d) :=
  rolledGoodBelow L _ d le_rfl

/-- `step` with equality on every block date. -/
theorem rolledSteps (L : ℕ → Rolling.Step) {s : ℕ} (h4 : s%4=0) (hs : s≤36) :
    ∀ d∈datesFrom s,∀ a,Rolling.roll (L d) (rolled L (d+4)) a ≤ rolled L d a := by
  intro d m a
  have := datesFromMem h4 hs m
  rw [rolledStep L (d:=d) (by omega)]

/-- `paidOf` with `T := rolled L`. Only `accept` and the physical set-up of the shapes
    remain. -/
theorem paidRolled {p : ℕ} {J : Type} {L : ℕ → Rolling.Step} {s q f : ℕ}
    (S : J → Fin p → Finset Seed) (D : J → Finset (Teams p)) (H : J → Fin p → Bool)
    (C : J → Tape → Fin p → Account) (B : J → ℕ)
    (h : ∀ i,B i≤44) (h4 : s%4=0) (hs : s≤36) (hq : p≤q) (vr : Wave.valid q f)
    (ok : ∀ i l,stable (S i l))
    (initial : ∀ i t l,ready (goal (B i) t) s (S i l) (C i t l))
    (hot : ∀ i t l,(C i t l).hot=H i l)
    (g : ℕ) (M : Policies)
    (accept : ∀ d∈datesFrom s,Colors.accepts (n:=p) g q f d M (L d)) (i : J) :
    wholeMean (S i) (fun z => Contacts.Masks.ind (allEvent (D i) s (B i) q f (datesFrom s) (H i) z)) ≤
      rateOf (S i) (C i) (H i) s (rolled L) :=
  paidOf (T:=rolled L) S D H C B h h4 hs hq vr ok initial hot g M (rolledGood L)
    (fun k h _ => rolledPay L k h) accept (rolledSteps L h4 hs) i

#print axioms rolledGood
#print axioms terminalExact
#print axioms rolledPay
#print axioms rolledSteps
#print axioms paidRolled
end Coins.Account.CarrierRolled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
