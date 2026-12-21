import Uniform2754OrderedCarrierPool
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

variable {τ : Tape}

variable {G d : ℕ} {y : Seed}

theorem directions.existsDate (w : Contacts.Path) (s G : ℕ) (x : Seed) :
    ∃ d ∈ range (G+1), directions w s G d x := by
  let stop (b : ℕ) := b=G ∨ (play x).dir (s+b) ≠ w.dir (s+b)
  have ex : ∃ b, stop b := ⟨G,Or.inl rfl⟩
  let d := Nat.find ex
  have hi : d ≤ G := Nat.find_min' ex (Or.inl rfl : stop G)
  have atD : stop d := Nat.find_spec ex
  refine ⟨d,mem_range.mpr (by omega),?_⟩
  intro b hb
  constructor
  · intro eq
    by_contra miss
    have e : b=d := by omega
    subst b
    exact (atD.resolve_left (by omega)) eq
  intro lt
  by_contra diff
  exact (Nat.find_min ex lt) (Or.inr diff)

theorem directions.only {e : ℕ} (hd : d ≤ G) (he : e ≤ G)
    (a : directions w s G d y) (b : directions w s G e y) : d=e := by
  rcases lt_trichotomy d e with l|r|h
  · exact False.elim (lt_irrefl d ((a d (by omega)).mp ((b d (by omega)).mpr l)))
  · exact r
  exact False.elim (lt_irrefl e ((b e (by omega)).mp ((a e (by omega)).mpr h)))

theorem carrierPartition (w : Contacts.Path) (s G : ℕ) (F : Seed → ℚ) :
    (∑ d ∈ range (G+1), ∑ x ∈ carrierPool w s G d, F x) =
      ∑ x ∈ anchoredAt s (w.site s), F x := by
  simp only [carrierPool,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  obtain ⟨d,hd,hit⟩ := directions.existsDate w s G x
  rw [sum_eq_single_of_mem d hd,if_pos hit]
  intro e he diff
  exact if_neg fun yes => diff (directions.only (Nat.le_of_lt_succ (mem_range.mp he))
    (Nat.le_of_lt_succ (mem_range.mp hd)) yes hit)
#print axioms carrierPartition
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
