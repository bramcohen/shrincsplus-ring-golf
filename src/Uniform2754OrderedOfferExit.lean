import Uniform2754ChainRepairPhysicalRollingPrice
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

def matchesRun (live : ℕ → Bool) (G P d : ℕ) :=
  ∀ i < min P (min G (d+1)), live i = true ↔ i < d


def accepts (live : ℕ → Bool) (G P d e : ℕ) :=
  matchesRun live G P d ∧ (min G P ≤ d → d = min G P + e)

theorem sameExit {live : ℕ → Bool} {G P d d' e : ℕ}
    (hd : d ≤ G) (hd' : d' ≤ G) (x : accepts live G P d e) (y : accepts live G P d' e) :
    d=d' := by
  have le (d d' : ℕ) (_hd : d ≤ G) (_hd' : d' ≤ G)
      (x : accepts live G P d e) (y : accepts live G P d' e) : d ≤ d' := by
    by_contra! lt
    by_cases inside : d' < min G P
    · exact lt_irrefl d' ((y.1 d' (by omega)).mp ((x.1 d' (by omega)).mpr lt))
    have a := y.2 (by omega)
    have b := x.2 (by omega)
    omega
  exact le_antisymm (le d d' hd hd' x y) (le d' d hd' hd y x)

def shares (live : ℕ → Bool) (G P d : ℕ) (W : ℕ → ℚ) :=
  ∑ e ∈ range (G-P+1), if accepts live G P d e then W e else 0

theorem sharesBound (live : ℕ → Bool) (G P : ℕ) (W : ℕ → ℚ)
    (nn : ∀ e ∈ range (G-P+1), 0 ≤ W e) :
    (∑ d ∈ range (G+1), shares live G P d W) ≤ ∑ e ∈ range (G-P+1), W e := by
  unfold shares
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  by_cases some : ∃ d ∈ range (G+1), accepts live G P d e
  · obtain ⟨d,hd,x⟩ := some
    rw [sum_eq_single_of_mem d hd,if_pos x]
    intro b hb bad
    exact if_neg fun y => bad (sameExit (Nat.le_of_lt_succ (mem_range.mp hb))
      (Nat.le_of_lt_succ (mem_range.mp hd)) y x)
  rw [sum_eq_zero (fun d hd => if_neg (fun y => some ⟨d,hd,y⟩))]
  exact nn _ he

#print axioms sharesBound
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
