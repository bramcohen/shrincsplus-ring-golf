import Uniform2754CompleteCenterRenew
import Uniform2754ChainRepairPhysicalAdmission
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

namespace Coins.Density
open Coins.Account Paired Wide.Repair.Hybrid
open PhysicalRanks
variable {n s B : ℕ} {c : Fin n → Account} {g : Fin n → List Act}
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected

open Paths

def startAccount (C : Finset (Fin n)) (i : Fin n) : Account :=
  if i ∈ C then .ordinary (.center (2^46)) else .ordinary .fresh

theorem centerReady (hs : s ≤ 36) (B : ℕ) (C : Finset (Fin n)) (t : Tape)
    (S : Fin n → Finset Seed) (i : Fin n) :
    ready (goal B t) s (centerSlice s B C t S i) (startAccount C i) := by
  intro V sub
  by_cases hi : i ∈ C
  · have same (x : Seed) (hx : x ∈ V) : (play x).site s = (goal B t).site s :=
      (mem_filter.mp (sub hx)).2 hi
    rw [startAccount,if_pos hi]
    exact ⟨freeSource (by omega) (fun x hx y hy => (same x hx).trans (same y hy).symm),same⟩
  rw [startAccount,if_neg hi]
  trivial

/-- The reference tape need only admit this archive once. All other
tapes of the same prefix and tail use its translated test. -/
theorem centerAdmission (hs : s ≤ 36) (hB : B ≤ s)
    (T K A M C : Finset (Fin n)) (sub : T ⊆ A) (centers : C ⊆ A)
    (v : DrawRanks n) (t : Tape) (U : Finset Tape)
    (tail : ∀ r ∈ U, ∀ i : Fin (46-s), r ⟨i.val,by omega⟩ = t ⟨i.val,by omega⟩)
    (q : ℕ) (copies : ∀ y, (U.filter fun r => displacement s B r t = y).card ≤ q)
    (S : Fin n → Finset Seed) (level : Fin n → ℕ) (d : Fin n → ℚ) (dn : ∀ i, 0 ≤ d i)
    (mean : ∀ i ∈ A, meanBound s (S i) (d i))
    (peak : ∀ i ∈ A, bounded s (S i) (d i * surcharge M level i))
    {g : ℕ} {bs : List ℕ} (dates : Account.calendar s bs)
    {E : ℕ → ℕ → ℚ} (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0 ≤ E K.card (T.card-K.card))
    (u : Archive n) (idle : ∀ i, i ∉ A → ∀ a ∈ u.orders g (startAccount C) bs i, a = .idle)
    {x : Fin n → Seed} (yes : u.admits B t s g (startAccount C) bs T K x) :
    (∑ r ∈ U, avg (fun a => renewCount B
      (u.slice B r s g (centerSlice s B C r S) (startAccount C) bs) T K (switchRanks T v a) r)) ≤
      (q : ℚ) * (2049 * ((∏ i ∈ A, d i) * markedFactor M A level) *
        u.price (centerSlice s B C t (expand S A)) (startAccount C) s g bs T K E) := by
  have paid := admitted (v:=v) (by omega : B ≤ 44) dates tbl pos
    (centerReady hs B C t (expand S A)) yes
  have line (i) : program s (startAccount C i) (u.orders g (startAccount C) bs i) :=
    (yes.1 i).1
  have hfac : 0 ≤ markedFactor M A level := add_nonneg zero_le_one
    (sum_nonneg fun _ _ => weight_nn _ _)
  have hd : 0 ≤ ∏ i ∈ A, d i := prod_nonneg fun i _ => dn i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left paid (by positivity)) (Nat.cast_nonneg q))
  rw [← Return.avgMultiple,← Return.avgMultiple]
  let F := fun r a => renewCount B (u.slice B r s g (centerSlice s B C r S)
    (startAccount C) bs) T K (switchRanks T v a) r
  have swap : (∑ r ∈ U, avg (F r)) = avg (fun a => ∑ r ∈ U, F r a) := by
    unfold avg
    rw [← sum_div,sum_comm]
  rw [swap]
  exact avgMono fun a => centerRenew hs hB line T K A M C sub centers idle
    (switchRanks T v a) t U tail q copies S level d dn mean peak

#print axioms centerAdmission
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
