import Uniform2754ChainDetailedReceipt
import Uniform2754ChainDetailedSum
import Uniform2754ChainCompactPages
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open Contacts

abbrev Archive := ℕ → ℕ → ChainCompact.Page.Store

def plan (a : Archive) : ChainBins.Plan :=
  fun k i => book (Event.width k)
    (ChainCompact.Page.support (a (i.val+1) (Event.width k)) (i.val+1))
    (ChainCompact.Page.price (a (i.val+1) (Event.width k)) (i.val+1))

def Checks (a : Archive) := ∀ (k : Fin 3) (i : Fin 28), ∀ b < 11,
    ∀ s : Fin (i.val+1) → Kind, valid b s →
    ChainCompact.Page.support (a (i.val+1) (Event.width k)) (i.val+1) b (state s) →
    ∀ j, j ≤ 65 → ∃ R, Group.Cover (Event.width k) b s (plan a k i (b+1)) j R ∧
      Group.total (Event.width k) b s R ≤
        ChainCompact.Page.price (a (i.val+1) (Event.width k)) (i.val+1) b (state s) j

theorem authorized {a : Archive} (ok : Checks a) (k : Fin 3) (i : Fin 28) :
    Receipt (Event.width k) (plan a k i) :=
  receipt (widthOK k) (by simp) (by simp)
    ⟨fun _ _ _ _ _ => ChainCompact.Page.nonneg ..,ok k i⟩

def initialInt (a : Archive) (u q j k : ℕ) :=
  let s := start k
  let v := Small.Packed.Series.bank q u 0 k
  if ChainCompact.Page.support (a q u) q 0 s then
    min (ChainCompact.Page.lane (a q u) q 0 s false j) v
  else v

theorem initialEq (a : Archive) (u q j k : ℕ) :
    price q u (ChainCompact.Page.support (a q u) q) (ChainCompact.Page.price (a q u) q) j k =
      (initialInt a u q j k:ℚ)/ChainGuard.U := by
  unfold price initialInt
  dsimp only
  split
  · rename_i h
    rw [Nat.cast_min, ← min_div_div_right (show (0:ℚ) ≤ ChainGuard.U by positivity)]
    try rfl
  rename_i h
  rfl

def Match (a : Archive) (v : Prices) (j : ℕ) :=
  ∀ (k : Fin 3) (i : Fin 28), ∀ r ≤ i.val+1,
    initialInt a (Event.width k) (i.val+1) j r = v (Event.width k) (i.val+1) r

theorem sumEq {a : Archive} {v : Prices} {j : ℕ} (e : Match a v j) :
    paid (plan a) j = amount v := by
  rw [← totalEq,paid]
  apply congrArg Ledger2754.charge
  apply congrArg tableCost
  funext k i
  dsimp only [ledger,plan]
  rw [exactRate,Fintype.card_fin]
  apply congrArg (Load.unitCap k * ·)
  unfold expectation
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [initialEq,e k i r (Nat.lt_succ_iff.mp (mem_range.mp hr))]

theorem assembled {a : Archive} {v : Prices} {lo hi direct : ℚ} (ok : Checks a)
    (e : Match a v 16) (bill : amount v ≤ direct)
    (h : Ledger2754.ClosedHigh.Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731)
    (pool : 151/138*(lo+hi)+direct ≤ 1945384271/10^5) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain :=
  pooled (authorized ok) ((sumEq e).le.trans bill) h low high pool
#print axioms assembled
end
end Uniform2754.ChainDetailed
