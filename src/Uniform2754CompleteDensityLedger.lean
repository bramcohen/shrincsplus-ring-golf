import Uniform2754CompleteRenew
import Uniform2754CompleteDebit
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

namespace Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _
open Coins.Account PhysicalRanks Paired Wide.Repair.Hybrid
variable {bs : List ℕ} {us : Atlas (Fin n)} {m : Masks} {g : ℕ} {X : Tracks n}
    {z : Lanes n} {i : Fin n} {K T : Finset (Fin n)} {v : DrawRanks n}
    {S : Fin n → Finset Seed} {t : Tape} {c : Fin n → Account}
    {a : Fin n → Contacts.Path} {q f : ℕ} {R : Ranks (Fin n)} {p : Choose (Fin n)}

def bill (d : Fin n → ℚ) (N : Fin n → ℕ) (c : Fin n → Account) (s g : ℕ) (m : Masks)
    (X : Tracks n) (bs : List ℕ) (us : Atlas (Fin n)) (T K : Finset (Fin n)) (E : ℕ → ℕ → ℚ) :=
  let z := terminalLane T K
  if K⊆T then
    total N c s d (Account.backward g m X z bs us) *
    (∏ i,traceRate g m X z i bs us) * E K.card (T.card-K.card)
  else 0

theorem chargeWithDensity (d : Fin n → ℚ)
    (nn : ∀ i, 0 ≤ d i) (bound : ∀ i, c i = .ordinary .fresh → bounded s (S i) (d i)) {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : Account.calendar s bs)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,Account.ready (goal B t) s (S i) (c i))
    (start : ∀ i,(c i).hot=Account.live (a i) (goal B t) s)
    (physical : ∀ i b,Models (a i) (goal B t) b (X i b))
    (legal : Wide.Repair.Hybrid.possible p g q f a (goal B t) R bs us)
    (key : ∀ i,i∈K ↔ Account.live (a i) (goal B t) 36=true) :
    let mask := Wide.Repair.missing a (goal B t) R
    let D := restrict (goal B t) s S (acts g c mask X bs us)
    avg (fun A => renewCount B D T K (switchRanks T v A) t) ≤
      bill d (fun i => (S i).card) c s g mask X bs us T K E := by
  dsimp only

  let mask := Wide.Repair.missing a (goal B t) R
  let z := Account.backward g mask X (terminalLane T K) bs us
  let A := active c z
  let jobs := acts g c mask X bs us
  have line (i) : program s (c i) (jobs i) :=
    (compile i (X i) dates legal (fun b _ => physical i b) (start i)).1
  have low : s ≤ 36 := by cases bs <;> simp only [Account.calendar] at dates <;> omega
  have smaller : ∀ i ∈ A, bounded s (S i) (d i) :=
    fun i hi => bound i (mem_filter.mp hi).2.2
  have paid := Account.charged (v:=v) h dates tbl pos (readyExpand initial z)
    start physical legal key
  dsimp only at paid
  have posd : 0 ≤ ∏ i ∈ A,d i := prod_nonneg (fun i _ => nn i)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left paid posd).trans_eq ?_)
  · rw [← Return.avgMultiple]
    exact avgMono fun r => renewBound low line S A d smaller T K (switchRanks T v r) t
  unfold ledger bill
  dsimp only
  split
  · rw [←mul_assoc,←mul_assoc]
    exact congrArg (fun r => r * (∏ i,traceRate g mask X (terminalLane T K) i bs us) *
      E K.card (T.card-K.card)) (expandTotal S c s d z)
  exact mul_zero _

#print axioms chargeWithDensity
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
