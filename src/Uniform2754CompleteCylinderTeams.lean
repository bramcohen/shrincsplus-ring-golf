import Uniform2754CompleteCylinderEvaluate
import Uniform2754CompleteCylinderMerge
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

theorem cylinderTeams {b : ℕ} (hb : b ≤ s) (hs : s ≤ 36) (hB : B ≤ s)
    (C M : Finset (Fin n)) (U : Finset Tape)
    (front : ∀ t ∈ U, ∀ r ∈ U, ∀ i < b, bitAt r i = bitAt t i)
    (site : ∀ t ∈ U, ∀ r ∈ U, (goal B r).site b = (goal B t).site b)
    (tail : ∀ t ∈ U, ∀ r ∈ U, ∀ i : Fin (46-s), r ⟨i.val,by omega⟩ = t ⟨i.val,by omega⟩)
    (S : Fin n → Finset Seed) (last : Fin n → ℕ)
    (early : ∀ i, last i ≤ s) (plain : ∀ i ∉ M, last i = b)
    (closed : ∀ i, TailClosed ((early i).trans (by omega : s ≤ 46)) (S i))
    (dates : Account.calendar s bs) (hq : n ≤ q) (vr : Wave.valid q f)
    {E : ℕ → ℕ → ℚ} (D : Finset (Teams n))
    (tbl : ∀ i : Teams n, table8 i.live.card (i.all.card-i.live.card) ≤ i.cost E)
    (pos : ∀ i : Teams n, 0 ≤ i.cost E)
    (g : ℕ) (policy : Policies) {F : ℕ → Lanes n → ℚ}
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f policy F bs)
    (A : Finset (Lanes n))
    (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ (startAccount C i).hot=true) → a∈A) :
    let H := fun i => (startAccount C i).hot
    let l := min (s-b) 11
    let level := fun i => l-(s-last i)
    (∑ i ∈ D, avg (fun v => ∑ t ∈ U, avg (fun a => avg (fun w =>
      ∑ x ∈ Fintype.piFinset (centerSlice s B C t S),
        Contacts.Masks.ind (requests s B q f bs i.all i.live H v t a w x))))) ≤
      ((ceiling (2^(s-b)) : ℚ) * 2049 * ∏ i, ((S i).card : ℚ)) *
      ∑ a ∈ A, cylinderFee M level l a * F s a := by
  intro H l level
  choose V pass bound using fun i : Teams n =>
    cylinderMerge (T:=i.all) (K:=i.live) (E:=E) hb hs hB C M U front site tail
      S last early plain closed dates hq vr (tbl i) (pos i) g policy
  have legal : ∀ j ∈ D.sigma V, admittedForm bs g q f policy H j := by
    rintro ⟨i,u⟩ hu
    exact pass i u (mem_sigma.mp hu).2
  refine (sum_le_sum fun i _ => bound i).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
    (prod_nonneg fun _ _ => Nat.cast_nonneg _))
  refine le_trans ?_ (evaluateCylinder M level l dates low atEnd localFees A start _ legal)
  rw [sum_sigma]
  exact le_rfl

#print axioms cylinderTeams
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
