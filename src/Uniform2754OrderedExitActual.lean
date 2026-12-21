import Uniform2754OrderedExitWeighted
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
variable {G d : ℕ}




def terminalMean (B : ℕ) (S : Fin n → Finset Seed) (j : Tagged n) (v : DrawRanks n) (t : Tape) :=
  avg (fun R => renewCount B S j.1.all j.1.live (switchRanks j.1.all v R) t)

def submitted (bs : List ℕ) (keep : ℕ → Tagged n → Prop) (price : ℕ → Tagged n → ℚ)
    (d : ℕ) (j : Tagged n) := if keep d j then chargeAt bs j (price d j) else 0

theorem actualSweep {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm bs g q f M H j)
    (i : Fin n) (G P : ℕ) (keep : ℕ → Tagged n → Prop)
    (sets : ℕ → Tagged n → Fin n → Finset Seed) (tape : ℕ → Tagged n → Tape)
    (draw : ℕ → Tagged n → DrawRanks n) (h : B ≤ 44) (hg : G ≤ 8)
    (nn : ∀ j ∈ V, 0 ≤ j.1.cost table8)
    (cap : ∀ j ∈ V, j.1.cost table8 ≤ j.1.cost E)
    (seen : ∀ d ∈ range (G+1), ∀ j ∈ V, keep d j → matchesRun (follows j.2.tracks i s) G P d)
    (cross : ∀ d ∈ range (G+1), ∀ j ∈ V, keep d j → P < G → P ≤ d → i ∈ j.1.live ∧
      ∀ x ∈ sets d j i, trace (G-P) (d-P) (play x) (goal B (tape d j)))
    (pay : ∀ d ∈ range (G+1), ∀ j ∈ V, keep d j →
      ∀ k, due (creditOne i (min G (d+1)) ρ) g bs j (goal B (tape d j)) (sets d j) k) :
    (∑ d ∈ range (G+1), (∑ j∈V, submitted bs keep
      (fun d j => terminalMean B (sets d j) j (draw d j) (tape d j)) d j) / 2^min G (d+1)) ≤
      ∑ a∈A,firstCost ρ a * F s a := by
  refine exitSweep dates ρ good low atEnd localFees A start V valid i G P _ nn cap ?_
  intro d hd j hj
  constructor
  · intro miss
    unfold submitted
    exact if_neg (fun yes => miss (seen d hd j hj yes))
  intro _
  unfold submitted
  split
  next yes =>
    exact chargeBound dates (valid j hj)
      (stopReceipt (v:=draw d j) h good i hg (Nat.le_of_lt_succ (mem_range.mp hd)) (nn j hj)
        (cross d hd j hj yes) (pay d hd j hj yes))
  rw [zero_div]
  refine mul_nonneg (prod_nonneg fun k _ => good k _) (mul_nonneg (chainNonneg ..) ?_)
  unfold exitFee
  split
  · exact nn j hj
  exact rowShareNN (nn j hj) i
#print axioms actualSweep
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
