import Uniform2754CompleteCylinderAnchor
import Uniform2754ChainRepairPhysicalMergeRanks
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

theorem cylinderMerge {b : ℕ} (hb : b ≤ s) (hs : s ≤ 36) (hB : B ≤ s)
    (C M : Finset (Fin n)) (U : Finset Tape)
    (front : ∀ t ∈ U, ∀ r ∈ U, ∀ i < b, bitAt r i = bitAt t i)
    (site : ∀ t ∈ U, ∀ r ∈ U, (goal B r).site b = (goal B t).site b)
    (tail : ∀ t ∈ U, ∀ r ∈ U, ∀ i : Fin (46-s), r ⟨i.val,by omega⟩ = t ⟨i.val,by omega⟩)
    (S : Fin n → Finset Seed) (last : Fin n → ℕ)
    (early : ∀ i, last i ≤ s) (plain : ∀ i ∉ M, last i = b)
    (closed : ∀ i, TailClosed ((early i).trans (by omega : s ≤ 46)) (S i))
    (dates : Account.calendar s bs) (hq : n ≤ q) (vr : Wave.valid q f)
    {E : ℕ → ℕ → ℚ} (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0 ≤ E K.card (T.card-K.card))
    (g : ℕ) (policy : Policies) :
    let H := fun i => (startAccount C i).hot
    let l := min (s-b) 11
    let level := fun i => l-(s-last i)
    ∃ W : Finset (Archive n),
      (∀ u ∈ W, permittedForm bs g q f policy T K H u) ∧
      avg (fun v => ∑ t ∈ U, avg (fun A => avg (fun w =>
        ∑ x ∈ Fintype.piFinset (centerSlice s B C t S),
          Contacts.Masks.ind (requests s B q f bs T K H v t A w x)))) ≤
        ((ceiling (2^(s-b)) : ℚ) * 2049 * ∏ i, ((S i).card : ℚ)) *
        ∑ u ∈ W, (u.rate bs * (markedFactor M (u.occupied g bs T K) level *
          (u.tailPrice g bs T K E / ((2 : ℚ)^l)^(u.occupied g bs T K).card))) * markedRate bs u := by
  intro H l level
  choose V pass bound using fun v => cylinderAnchor (R:=symbols v) hb hs hB C M v U
    front site tail S last early plain closed dates hq vr tbl pos
    (requests s B q f bs T K H v) (by
      intro t _ A w x _ p
      obtain ⟨cover,start,key,term⟩ := p
      refine ⟨?_,start,key,term⟩
      intro d hd j
      have stop := tiny dates d hd
      exact (cover d hd j).imp_right (preserved A w (by omega)).mp) g policy
  obtain ⟨W,cover⟩ := joinFinite (fun v (_ : Unit) => V v)
  have forms (u) (h : u ∈ W) : permittedForm bs g q f policy T K H u := by
    obtain ⟨v,_,hu⟩ := (cover u).mp h
    obtain ⟨t,_,ht⟩ := (pass v u hu).1
    exact ⟨⟨v,erase ht⟩,(pass v u hu).2⟩
  refine ⟨W,forms,(avgMono bound).trans ?_⟩
  rw [Return.avgMultiple]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    (prod_nonneg fun _ _ => Nat.cast_nonneg _))
  refine scored dates V W
    (fun u => u.rate bs * (markedFactor M (u.occupied g bs T K) level *
      (u.tailPrice g bs T K E / ((2 : ℚ)^l)^(u.occupied g bs T K).card))) ?_ ?_ ?_ ?_
  · exact fun v u hu => (cover u).mpr ⟨v,(),hu⟩
  · intro u hu
    refine mul_nonneg (forms u hu).2.1 (mul_nonneg ?_ (div_nonneg ?_ (pow_nonneg (pow_nonneg (by norm_num) _) _)))
    · exact add_nonneg zero_le_one (sum_nonneg fun _ _ => weight_nn _ _)
    unfold Archive.tailPrice
    split
    · exact mul_nonneg (prod_nonneg fun _ _ => traceNN) pos
    exact le_rfl
  · intro u hu d hd
    obtain ⟨v,k⟩ := (forms u hu).1
    rw [k.1,fullMask,if_neg hd]
  intro v u hu
  obtain ⟨t,_,ht⟩ := (pass v u hu).1
  exact (erase ht).1

#print axioms cylinderMerge
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
