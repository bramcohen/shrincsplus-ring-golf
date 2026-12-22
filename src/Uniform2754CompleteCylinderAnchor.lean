import Uniform2754CompleteArchiveCost
import Uniform2754ChainRepairPhysicalUnionBound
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

/-- The finite archive family is shared by all target tapes in a
cylinder. Each archive uses one witness tape for its own price. -/
theorem cylinderAnchor {b : ℕ} (hb : b ≤ s) (hs : s ≤ 36) (hB : B ≤ s)
    (C M : Finset (Fin n)) (v : DrawRanks n) (U : Finset Tape)
    (front : ∀ t ∈ U, ∀ r ∈ U, ∀ i < b, bitAt r i = bitAt t i)
    (site : ∀ t ∈ U, ∀ r ∈ U, (goal B r).site b = (goal B t).site b)
    (tail : ∀ t ∈ U, ∀ r ∈ U, ∀ i : Fin (46-s), r ⟨i.val,by omega⟩ = t ⟨i.val,by omega⟩)
    (S : Fin n → Finset Seed) (last : Fin n → ℕ)
    (early : ∀ i, last i ≤ s) (plain : ∀ i ∉ M, last i = b)
    (closed : ∀ i, TailClosed ((early i).trans (by omega : s ≤ 46)) (S i))
    (dates : Account.calendar s bs) (hq : n ≤ q) (vr : Wave.valid q f)
    {E : ℕ → ℕ → ℚ} (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0 ≤ E K.card (T.card-K.card))
    (P : Tape → Ranks ↥T → Bonus n → (Fin n → Seed) → Prop)
    (event : ∀ t ∈ U, ∀ A w x, x ∈ Fintype.piFinset (centerSlice s B C t S) → P t A w x →
      offered bs q f R (play ∘ shifts w x) (goal B (Coins.shift w t)) ∧
      (∀ i,(startAccount C i).hot = live (play (shifts w x i)) (goal B (Coins.shift w t)) s) ∧
      (∀ i,i ∈ K ↔ live (play (shifts w x i)) (goal B (Coins.shift w t)) 36 = true) ∧
      terminalTrial B T K (switchRanks T v A) t w.1 x w.2)
    (g : ℕ) (policy : Policies) :
    let l := min (s-b) 11
    let level := fun i => l-(s-last i)
    ∃ V : Finset (Archive n),
      (∀ u ∈ V, (∃ t ∈ U, u.permitted bs g q f policy T K R B t) ∧ 0 ≤ u.rate bs ∧
        compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i, u.initial g bs T K i = .centered ↔ (startAccount C i).hot = true)) ∧
      (∑ t ∈ U, avg (fun A => avg (fun w => ∑ x ∈ Fintype.piFinset (centerSlice s B C t S),
        Contacts.Masks.ind (P t A w x)))) ≤
        ((ceiling (2^(s-b)) : ℚ) * 2049 * ∏ i, ((S i).card : ℚ)) *
        ∑ u ∈ V, u.rate bs * (markedFactor M (u.occupied g bs T K) level *
          (u.tailPrice g bs T K E / ((2 : ℚ)^l)^(u.occupied g bs T K).card)) := by
  let c := startAccount C
  let D := fun t => centerSlice s B C t S
  let cond := fun j : Tape × Trial T => j.1 ∈ U ∧
    j.2.2.2 ∈ Fintype.piFinset (D j.1) ∧ P j.1 j.2.1 j.2.2.1 j.2.2.2
  let test := fun (j : Tape × Trial T) (u : Archive n) =>
    u.selected bs g q f policy (terminalLane T K) R (play ∘ shifts j.2.2.1 j.2.2.2)
      (goal B (Coins.shift j.2.2.1 j.1)) ∧ u.admits B j.1 s g c bs T K j.2.2.2
  have pay (j) (k : cond j) : Pays (test j) (Archive.rate bs) := by
    obtain ⟨e,l,r,_⟩ := event _ k.1 _ _ _ k.2.1 k.2.2
    exact draw (by omega : B ≤ 44) dates hq vr e l r T g policy
  obtain ⟨V,ok,meet⟩ := unite cond test _ pay
  refine ⟨V,?_,?_⟩
  · intro u hu
    obtain ⟨⟨j,k,sel,adm⟩,nn⟩ := ok u hu
    exact ⟨⟨j.1,k.1,j.2.2.1,j.2.2.2,sel⟩,nn,adm.2.2,anchor adm⟩
  let bill := fun t (u : Archive n) => u.rate bs * avg (fun a =>
    renewCount B (u.slice B t s g (D t) c bs) T K (switchRanks T v a) t)
  refine le_trans (b := ∑ t ∈ U, ∑ u ∈ V, bill t u) ?_ ?_
  · refine sum_le_sum fun t ht => byMean (B:=B) (D t) V T K v t (P t)
      (Archive.slice B t s g (D t) c bs) (Archive.rate bs) (fun u hu => (ok u hu).2) ?_
    intro A w x hx yes
    obtain ⟨W,faces,sum⟩ := meet (t,A,w,x) ⟨ht,hx,yes⟩
    refine ⟨W,?_,sum⟩
    intro u hu
    obtain ⟨⟨inside,_,adm⟩,nn⟩ := faces u hu
    exact ⟨⟨inside,included adm hx,(event t ht A w x hx yes).2.2.2⟩,nn⟩
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨⟨j,k,_,adm⟩,nn⟩ := ok u hu
  unfold bill
  rw [← mul_sum,mul_left_comm _ (u.rate bs)]
  exact mul_le_mul_of_nonneg_left (archiveCost hb hs hB C M v j.1 U
    (front _ k.1) (site _ k.1) (tail _ k.1) S last early plain closed dates tbl pos adm) nn

#print axioms cylinderAnchor
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
