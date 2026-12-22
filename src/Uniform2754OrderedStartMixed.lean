import Uniform2754OrderedStartEntry
import Uniform2754CompleteDensityAnchor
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
set_option Elab.async false

namespace Coins.Account.Opening
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n B s g : ℕ} {bs : List ℕ} {K T : Finset (Fin n)}
    {v : DrawRanks n} {S : Fin n → Finset Seed} {t : Tape} {c : Fin n → Account}
    {u : Archive n} {x : Fin n → Seed} {i : Fin n}


open Coins.Density
local instance : DecidableEq Coins.Account := Classical.typeDecidableEq _

theorem Entry.replace {D F : Fin n → Finset Seed} {w : Contacts.Path} {p : ℚ}
    (e : Entry w D T K i p) (same : F i = D i) : Entry w F T K i p := by
  refine ⟨e.nonneg,fun h => ?_,fun h => ?_⟩
  · rw [same]
    exact e.idle h
  simpa only [selectedSeeds,same] using e.used h

def enlargeAt (M : Finset (Fin n)) (c : Fin n → Account) (z : Lanes n) :=
  univ.filter fun i => i ∉ M ∧ z i ≠ .none ∧ c i = .ordinary .fresh

def mixed (M : Finset (Fin n)) (R : Fin n → Lane → ℚ)
    (S : Fin n → Finset Seed) (c : Fin n → Account) (s : ℕ) (d : Fin n → ℚ)
    (i : Fin n) (l : Lane) :=
  if i ∈ M then R i l else Coins.Density.debit (S i).card (c i) s l (d i)

def before (M : Finset (Fin n)) (R : Fin n → Lane → ℚ)
    (S : Fin n → Finset Seed) (c : Fin n → Account) (s : ℕ) (z : Lanes n)
    (i : Fin n) :=
  if i ∈ M then R i (z i) else
    reserve (Coins.Density.expand S (enlargeAt M c z) i).card (c i) s (z i)

theorem splitPrice (M : Finset (Fin n)) (R : Fin n → Lane → ℚ)
    (S : Fin n → Finset Seed) (c : Fin n → Account) (s : ℕ) (d : Fin n → ℚ) (z : Lanes n) :
    (∏ i ∈ enlargeAt M c z, d i) * (∏ i, before M R S c s z i) =
      ∏ i, mixed M R S c s d i (z i) := by
  rw [enlargeAt,prod_filter,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases mark : i ∈ M
  · simp [mark,before,mixed]
  simp only [mark,before,mixed,if_false,not_false_eq_true,true_and]
  by_cases h : z i ≠ .none ∧ c i = .ordinary .fresh
  · have no : Account.far (c i) (Account.earliest s (z i)) = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      have a := Account.due e
      rw [h.2] at a
      exact a
    rw [Coins.Density.debit,if_pos h,if_pos h,reserve,if_neg h.1,Account.price,no,if_neg (by decide),h.2]
    rfl
  simp only [Coins.Density.debit,Coins.Density.expand,enlargeAt,mem_filter,mem_univ,mark,not_false_eq_true,true_and,if_neg h,one_mul]

theorem mixedAdmission (M : Finset (Fin n)) (R : Fin n → Lane → ℚ)
    (d : Fin n → ℚ) (h : B ≤ 44) (dates : calendar s bs)
    (yes : u.admits B t s g c bs T K x) {E : ℕ → ℕ → ℚ}
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0 ≤ E K.card (T.card-K.card))
    (initial : ∀ i ∉ M, ready (goal B t) s (S i) (c i))
    (nn : ∀ i ∉ M, 0 ≤ d i)
    (small : ∀ i ∉ M, c i = .ordinary .fresh → Coins.Density.bounded s (S i) (d i))
    (marker : K ⊆ T → ∀ i ∈ M, Entry (goal B t) (u.slice B t s g S c bs) T K i
      (R i (lane u g bs T K i) * rate u g bs T K i)) :
    avg (fun A => renewCount B (u.slice B t s g S c bs) T K (switchRanks T v A) t) ≤
      if K ⊆ T then (∏ i, mixed M R S c s d i (lane u g bs T K i)) *
        (∏ i, rate u g bs T K i) * E K.card (T.card-K.card)
      else 0 := by
  let z := lane u g bs T K
  let A := enlargeAt M c z
  have low : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  have subd (i) (hi : i ∈ A) := (mem_filter.mp hi).2
  have pay (sub : K ⊆ T) (i) : Entry (goal B t) (u.slice B t s g (Coins.Density.expand S A) c bs) T K i
      (before M R S c s z i * rate u g bs T K i) := by
    unfold before
    split
    · rename_i hi
      refine (marker sub i hi).replace ?_
      simp only [Archive.slice,restrict,Coins.Density.expand,A,enlargeAt,mem_filter,hi,not_true_eq_false,
        false_and,and_false,if_false]
    rename_i hi
    apply ordinary dates yes sub
    unfold Coins.Density.expand
    split
    · rename_i ha
      rw [(subd i ha).2.2]
      exact fun _ _ => True.intro
    exact initial i hi
  have paid := invoice (v:=v) h _ tbl pos pay
  have posd : 0 ≤ ∏ i ∈ A, d i := prod_nonneg fun i hi => nn i (subd i hi).1
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left paid posd).trans_eq ?_)
  · rw [← Return.avgMultiple]
    exact avgMono fun r => Coins.Density.renewBound low (fun i => (yes.1 i).1) S A d
      (fun i hi => small i (subd i hi).1 (subd i hi).2.2) T K (switchRanks T v r) t
  split
  · rw [←mul_assoc,←mul_assoc,splitPrice]
  exact mul_zero _

#print axioms mixedAdmission
end Coins.Account.Opening
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
