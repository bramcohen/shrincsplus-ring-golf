import Uniform2754CompleteOccupiedPrice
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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}
open Coins.Density
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected

/-- Only the occupied set and the suffix price depend on the archive.
All helpers, including the idle ones, contribute their prefix mass. -/
theorem archiveCost {b : ℕ} (hb : b ≤ s) (hs : s ≤ 36) (hB : B ≤ s)
    (C M : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (U : Finset Tape)
    (front : ∀ r ∈ U, ∀ i < b, bitAt r i = bitAt t i)
    (site : ∀ r ∈ U, (goal B r).site b = (goal B t).site b)
    (tail : ∀ r ∈ U, ∀ i : Fin (46-s), r ⟨i.val,by omega⟩ = t ⟨i.val,by omega⟩)
    (S : Fin n → Finset Seed) (last : Fin n → ℕ)
    (early : ∀ i, last i ≤ s) (plain : ∀ i ∉ M, last i = b)
    (closed : ∀ i, TailClosed ((early i).trans (by omega : s ≤ 46)) (S i))
    (dates : Account.calendar s bs)
    {E : ℕ → ℕ → ℚ} (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0 ≤ E K.card (T.card-K.card))
    (yes : u.admits B t s g (startAccount C) bs T K x) :
    let l := min (s-b) 11
    let level := fun i => l-(s-last i)
    let A := u.occupied g bs T K
    (∑ r ∈ U, avg (fun a => renewCount B
      (u.slice B r s g (centerSlice s B C r S) (startAccount C) bs) T K (switchRanks T v a) r)) ≤
      ((ceiling (2^(s-b)) : ℚ) * 2049 * ∏ i, ((S i).card : ℚ)) *
        (markedFactor M A level * (u.tailPrice g bs T K E / ((2 : ℚ)^l)^A.card)) := by
  let l := min (s-b) 11
  let level := fun i => l-(s-last i)
  let A := u.occupied g bs T K
  have bound (i) := laneDensity (early i) (by omega : s ≤ 46) (closed i) (min_le_right (s-b) 11)
  have peak (i) (_ : i ∈ A) : Density.bounded s (S i) (Density.baseRate l S i * surcharge M level i) := by
    have eq : surcharge M level i = 2^(level i) := by
      by_cases hm : i ∈ M
      · rw [surcharge,if_pos hm]
        change 1 + ((2 : ℚ)^(level i) - 1) = _
        ring
      have z : level i = 0 := by unfold level l; rw [plain i hm];omega
      simp [surcharge,hm,z]
    rw [eq]
    exact (bound i).2
  obtain ⟨sub,idle⟩ := archiveIdle yes
  refine (centerAdmission hs hB T K A M C sub (occupiedCenter yes) v t U tail _
    (targetCopies hb (by omega) t U front site tail) S level (Density.baseRate l S)
    (fun _ => by unfold Density.baseRate;positivity) (fun i _ => (bound i).1) peak dates tbl pos
    u idle yes).trans_eq ?_
  have eq := occupiedPrice l S E yes
  dsimp only at eq
  rw [mul_assoc 2049, mul_right_comm (∏ i ∈ A, Density.baseRate l S i), eq]
  unfold A level l
  ring

#print axioms archiveCost
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
