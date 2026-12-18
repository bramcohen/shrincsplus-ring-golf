import Uniform2754ChainRepairPhysicalTelescope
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
open PhysicalRanks Paired Wide.Repair.Hybrid
variable {bs : List ℕ} {us : Atlas (Fin n)} {m : Masks} {g : ℕ} {X : Tracks n}
    {z : Lanes n} {i : Fin n} {K T : Finset (Fin n)} {v : DrawRanks n}
    {S : Fin n → Finset Seed} {t : Tape} {c : Fin n → Account}
    {a : Fin n → Contacts.Path} {q f : ℕ} {R : Ranks (Fin n)} {p : Choose (Fin n)}

theorem endSound {d : Account} (h : sound d) (ys : List Act) :
    sound (process s d ys) := by
  induction ys generalizing d s with
  | nil => exact h
  | cons y ys ih => exact ih (stillSound h _)

theorem validSound {d : Account} {D : Finset Seed} (h : valid w s D d) (l : s≤36) :
    sound d := by
  intro b
  cases d with
  | ordinary u =>
    have f : u.holds w s D := by cases u <;> first | exact h | contradiction
    exact Credit.low f b
  | marked u M =>
    obtain ⟨age,ok⟩ := h
    cases b
    · exact (Nat.cast_nonneg _).trans ok.endCost
    exact ok.nn (lt_of_lt_of_le age l)

def ledger (N : Fin n → ℕ) (c : Fin n → Account) (s g : ℕ) (m : Masks)
    (X : Tracks n) (bs : List ℕ) (us : Atlas (Fin n)) (T K : Finset (Fin n)) (E : ℕ → ℕ → ℚ) :=
  let z := terminalLane T K
  if K⊆T then
    (∏ i,reserve (N i) (c i) s (backward g m X z bs us i)) *
    (∏ i,traceRate g m X z i bs us) * E K.card (T.card-K.card)
  else 0

theorem charged {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,ready (goal B t) s (S i) (c i))
    (start : ∀ i,(c i).hot=live (a i) (goal B t) s)
    (physical : ∀ i b,Models (a i) (goal B t) b (X i b))
    (legal : Wide.Repair.Hybrid.possible p g q f a (goal B t) R bs us)
    (key : ∀ i,i∈K ↔ live (a i) (goal B t) 36=true) :
    let mask := Wide.Repair.missing a (goal B t) R
    let D := restrict (goal B t) s S (acts g c mask X bs us)
    avg (fun A => renewCount B D T K (switchRanks T v A) t) ≤
      ledger (fun i => (S i).card) c s g mask X bs us T K E := by
  dsimp only
  have endOK (i) : (terminalLane T K i).honest (a i) (goal B t) 36 := by
    unfold Lane.honest
    rw [←key]
    unfold terminalLane
    by_cases j : i∈K <;> by_cases l : i∈T <;> simp [j,l]
  obtain ⟨ok,_⟩ := restore dates legal physical endOK
  have line (i) := compile i (X i) dates legal (fun b _ => physical i b) (start i)
  have low : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  have good (i) := validSound (initial i _ (Subset.refl _)) low
  refine (discountReceipt h tbl pos initial (g:=acts g c (Wide.Repair.missing a (goal B t) R) X bs us)
    line key).trans ?_
  unfold finalCost ledger
  dsimp only
  split
  · rw [←prod_mul_distrib]
    apply mul_le_mul_of_nonneg_right _ pos
    exact prod_le_prod (fun i _ => solvent (endSound (good i) _) _ _ _)
      (fun i _ => telescope (good i) dates ok (line i).1)
  exact le_rfl

#print axioms charged
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

