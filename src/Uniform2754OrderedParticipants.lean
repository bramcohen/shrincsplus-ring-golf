import Uniform2754OrderedGuardedTeams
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



variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

def participating (w : Contacts.Path) (a : Fin n → Contacts.Path) (l : Rows (Fin n))
    (pick : Fin 4 → Fin n) :=
  univ.filter fun i => awake w a i ∨ (∃ d,∃ m∈l d,m.key=i) ∨ ∃ d,pick d=i

theorem participantLive (i : Fin n) (hot : live (P i) w 36=true) :
    i ∈ participating w P l pick := by
  refine mem_filter.mpr ⟨mem_univ _,Or.inl ⟨0,?_⟩⟩
  intro bad
  change Reentry.event (P i) w 36 = .silent at bad
  change (Reentry.event (P i) w 36).central=true at hot
  rw [bad] at hot
  contradiction

theorem directSends (b : ℕ) :
    covered w P (symbols v) b ↔ ∃ i,sends (P i) w b (digit v.1 b) (digit (v.2 i) b) := by
  simp_rw [sends_eq]
  exact exists_or.symm

theorem participantFinish (rows : exactRows P w (symbols v) l)
    (guard : ∀ d,Contacts.Masks.supplies (endAt (P (pick d)) (column (v.2 (pick d))))
      (endAt w (column v.1)) d) :
    Finish w P v (participating w P l pick) l pick := by
  refine ⟨rows.layout.1,rows.keys,?_,?_,?_,fun _ h => (mem_filter.mp h).2,?_⟩
  · intro d
    rw [rows.layout.2,directSends]
    constructor
    · rintro ⟨i,send⟩
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨d,?_⟩⟩,send⟩
      intro silent
      rw [sends,silent] at send
      exact Nat.not_lt_zero _ send
    rintro ⟨i,_,send⟩
    exact ⟨i,send⟩
  · intro d m hm
    rcases rows d with h|h
    · rw [h.2] at hm;contradiction
    obtain ⟨small,mark,half⟩ := halfSmall h.2 hm
    exact ⟨small,half,mark⟩
  · intro d m hm
    exact mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl ⟨d,m,hm,rfl⟩)⟩
  intro d
  exact ⟨mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨d,rfl⟩)⟩,guard d⟩
#print axioms participantLive
#print axioms participantFinish
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
