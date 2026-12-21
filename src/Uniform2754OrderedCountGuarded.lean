import Uniform2754OrderedCountActual
import Uniform2754OrderedBilled
import Uniform2754OrderedGuardedTeams
import Uniform2754OrderedJointSweep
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


namespace Offers

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping
structure Counted (B s g : ℕ) (bs : List ℕ) (S : Fin n → Finset Seed)
    (i : Fin n) (G P d : ℕ) (ρ : Fin n → Lane → ℚ) (j : Tagged n) (t : Tape) : Prop where
  seen : matchesRun (follows j.2.tracks i s) G P d
  cross : P < G → P ≤ d → i ∈ j.1.live ∧
    ∀ x ∈ restricted B g bs S j t i, trace (G-P) (d-P) (play x) (goal B t)
  pay : ∀ k, due ρ g bs j (goal B t) (restricted B g bs S j t) k


variable {i : Fin n} {j : Tagged n} {G d : ℕ}
theorem fromRun {ρ : Fin n → Lane → ℚ} (dates : calendar s bs) (before : s<36)
    (one : (restricted B g bs S j t i).Nonempty)
    (run : ∀ y∈S i, prefixRun (play y) (goal B t) s G d)
    (pay : ∀ k, due ρ g bs j (goal B t)
      (restricted B g bs S j t) k) :
    Counted B s g bs S i G (36-s) d ρ j t := by
  obtain ⟨x,hx⟩ := one
  obtain ⟨mem,rows,key⟩ := inRows hx
  refine ⟨observedMatch dates rows (run x mem),?_,pay⟩
  intro cross on
  exact ⟨key.mp (observedCross (run x mem) before cross on).1,
    fun y hy => (observedCross (run y (inRows hy).1) before cross on).2⟩

#print axioms fromRun
theorem countGuarded {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (i : Fin n) (G P : ℕ) (D : Finset (Teams n))
    (h : B ≤ 44) (hg : G ≤ 8) (hq : n≤q) (vr : Wave.valid q f)
    (nn : ∀ j : Teams n, 0 ≤ j.cost table8)
    (cap : ∀ j : Teams n, j.cost table8 ≤ j.cost E)
    (τ : ℕ → Tape) (U : ℕ → Fin n → Finset Seed) (ok : ∀ d i,stable (U d i))
    (C : Tape → Fin n → Account) (hot : ∀ t i,(C t i).hot=H i)
    (pay : ∀ d ≤ G, ∀ (j : Tagged n) (v : DrawRanks n),
      admittedForm bs g q f M H j →
      witness B (τ d) s g q f M j.1.all j.1.live (symbols v) (U d) (C (τ d)) bs j.2 →
      Counted B s g bs (U d) i G P d ρ j (τ d)) :
    (∑ d ∈ range (G+1), guardedMean (τ d) (U d) (allEvent D s B q f bs H)) ≤
      ∑ a∈A,firstCost ρ a * F s a := by
  choose V v pass le using fun d => guardedTeams (τ:=τ d) h dates hq vr D (ok d) H (C (τ d)) (hot _) g M
  let W := (range (G+1)).biUnion V
  have valid (j) (hj : j∈W) : admittedForm bs g q f M H j := by
    obtain ⟨d,_,mem⟩ := mem_biUnion.mp hj
    exact (pass d j mem).1
  have dueAt (d) (hd : d∈range (G+1)) (j) (hj : j∈V d) :=
    pay d (Nat.le_of_lt_succ (mem_range.mp hd)) j (v d j)
      (pass d j hj).1 (pass d j hj).2
  refine le_trans ?_ (countActual dates ρ good low atEnd localFees A start W valid
    i G P (fun d j => j∈V d) (fun d j => restricted B g bs (U d) j (τ d)) (fun d _ => τ d) v h hg
    (fun j _ => nn j.1) (fun j _ => cap j.1)
    (fun d hd j _ hj => (dueAt d hd j hj).seen)
    (fun d hd j _ hj => (dueAt d hd j hj).cross)
    (fun d hd j _ hj => (dueAt d hd j hj).pay))
  apply sum_le_sum
  intro d hd
  refine (le d).trans (le_of_eq ?_)
  have sub : V d ⊆ W := fun j hj => mem_biUnion.mpr ⟨d,hd,hj⟩
  symm
  refine Eq.trans (sum_subset sub ?_).symm ?_
  · intro j _ hj
    exact if_neg hj
  apply sum_congr rfl
  intro j hj
  unfold submitted
  rw [if_pos hj]
  rfl
#print axioms countGuarded
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
