import Uniform2754PairedHighBroad
import Uniform2754PairedHighStarts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def common (k : ℕ) : ℕ :=
  if k = 0 then 7107943354528510883894720457990740485
  else if k = 1 then 2213938187156528419779743200493899892
  else 833222490665676444133240303474717489

def mix (p : HighRow.Table) (k q : ℕ) := if 60 ≤ q then common k else p k q
def widePrice (u q : ℕ) :=
  _root_.Alias29.FastRows.acc (fun k => _root_.Alias29.PairLite.choose q k * ((u-1)^(q-k) *
    max (Tape.highStart registered u q 0 k) (Tape.highStart registered u q 1 k))) (q+1)

theorem widePriceEq (u q : ℕ) (hu : 1 < u) :
    Tape.result registered u q 0 true = widePrice u q := by
  simp only [Tape.result,Tape.start,Tape.guarded,Tape.flag,Bool.false_eq_true,if_false,if_true,
    Tape.highStartEq _ _ _ _ _ hu,widePrice]

def WideChecks := ∀ k : Fin 3, widePrice (Event.width k) 73 ≤ common k.val * (Event.width k)^73
def ShortChecks (p : HighRow.Table) :=
  ∀ k q, q ∈ JoinedPrices.endpoints k → q < 60 → HighRow.Upper k q (p k.val q)

theorem wideRow (h : WideChecks) (k : Fin 3) : HighRow.Upper k 73 (common k.val) := by
  have hu : 1 < Event.width k := by
    have z := widthOK k
    rcases z with z|z|z <;> omega
  apply HighRow.byTape k 0
  rw [widePriceEq _ _ hu]
  exact h k

theorem piecewise {p : HighRow.Table} (h : ShortChecks p) (w : WideChecks) :
    largeBill (during bothRate) ≤ largeBill (during (HighRow.quoted (mix p))) := by
  apply largeMonotone
  intro k q l _
  unfold during
  split
  · rename_i u
    obtain ⟨a,_,c⟩ := tiers k q l u
    unfold HighRow.quoted mix
    split
    · have le : q ≤ 73 := by unfold edgeCut at u; split_ifs at u <;> omega
      obtain ⟨Q,t,b⟩ := wideRow w k
      exact (tier k q le).trans ((Paired.limit k _ true Q t).trans
        (mul_le_mul_of_nonneg_left b (Load.capPos _)))
    · rename_i lt
      obtain ⟨Q,t,b⟩ := h k _ (JoinedPrices.member k _ c) (by omega)
      exact (tier k q a).trans ((Paired.limit k _ true Q t).trans
        (mul_le_mul_of_nonneg_left b (Load.capPos _)))
  exact le_rfl

theorem mixedBill {p : HighRow.Table} (h : ShortChecks p) (w : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤
    scale * largeBill (during (HighRow.quoted (mix p))) * 10^6 := by
  rw [scaleBill]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (piecewise h w)
    (by decide +kernel : 0 ≤ scale)) (by positivity)

theorem cheaper (h : ∀ k q, q ∈ JoinedPrices.endpoints k → q < 60 → Covers k q (startsAt k.val q))
    (w : WideChecks) : largeBill (during (scaled bothRate)) * 10^6 ≤ 83511879/10^6 := by
  have a : ShortChecks replay := fun k q l b => viaFirst (h k q l b) (startsFit k q l)
  exact le_trans (mixedBill a w) (by decide +kernel)

theorem easier (h : ∀ k q, q ∈ JoinedPrices.endpoints k → q < 60 → Capped.Checked k q true)
    (w : WideChecks) : largeBill (during (scaled bothRate)) * 10^6 ≤ 85 := by
  have a : ShortChecks Capped.proposed := h
  exact le_trans (mixedBill a w) (by decide +kernel)
#print axioms cheaper
#print axioms easier
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
