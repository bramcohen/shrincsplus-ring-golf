import Uniform2754OrderedGuardedMean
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
theorem guardedComplete (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f)
    (ok : ∀ i,stable (S i))
    (H : Fin n → Bool) (C : Fin n → Account)
    (hot : ∀ i,(C i).hot=H i)
    (g : ℕ) (M : Policies) :
    ∃ U : DrawRanks n → Finset (Archive n),
      (∀ v,∀ u∈U v,witness B τ s g q f M T K (symbols v) S C bs u ∧ 0≤u.rate bs ∧
        compatible g u.masks u.tracks (terminalLane T K) bs u.rows ∧
        (∀ i,u.initial g bs T K i=.centered ↔ H i=true)) ∧
      guardedMean τ S (fun z => qualifies s B q f bs T K H z.1 z.2.1 z.2.2) ≤
        avg (fun v => ∑ u∈U v,u.rate bs * realized B g bs S T K v τ u) := by
  have offer (v : DrawRanks n) (A : Ranks ↥T) (b : Bonus n) (x : Fin n → Seed)
      (_ : x∈Fintype.piFinset S) (p : requests s B q f bs T K H v τ A b x) :
      offered bs q f (symbols v) (play ∘ shifts b x) (goal B (Coins.shift b τ)) ∧
      (∀ i,(C i).hot=live (play (shifts b x i)) (goal B (Coins.shift b τ)) s) ∧
      (∀ i,i∈K ↔ live (play (shifts b x i)) (goal B (Coins.shift b τ)) 36=true) ∧
      terminalTrial B T K (switchRanks T v A) τ b.1 x b.2 := by
    obtain ⟨cover,start,key,term⟩ := p
    refine ⟨?_,fun i => (hot i).trans (start i),key,term⟩
    intro d hd j
    have stop := tiny dates d hd
    exact (cover d hd j).imp_right (preserved A b (by omega)).mp
  choose U pass bound using fun v => narrowBound C h dates hq vr
    (requests s B q f bs T K H v τ) (offer v) g M
  refine ⟨U,?_,?_⟩
  · intro v u m
    simpa only [hot] using pass v u m
  rw [guardedRefresh ok (qualifies s B q f bs T K H) T]
  exact avgMono bound

#print axioms guardedComplete
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
