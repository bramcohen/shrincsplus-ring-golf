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


namespace Offers


/-- Each maximum is attained on an actual pair of inputs for that archive. -/
theorem maximize {I J A : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (U : I → J → Finset A) (V : Finset A) (cost : I → J → A → ℚ)
    (cover : ∀ a, a∈V ↔ ∃ i j,a∈U i j) :
    ∃ (v : A → I) (t : A → J), ∀ a∈V, a∈U (v a) (t a) ∧
      ∀ i j, a∈U i j → cost i j a ≤ cost (v a) (t a) a := by
  have pick (a : A) : ∃ x : I × J, a∈V → a∈U x.1 x.2 ∧
      ∀ i j,a∈U i j → cost i j a ≤ cost x.1 x.2 a := by
    by_cases m : a∈V
    · obtain ⟨i,j,h⟩ := (cover a).mp m
      let D := univ.filter fun z : I × J => a∈U z.1 z.2
      have ne : D.Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩
      obtain ⟨x,hx,top⟩ := exists_max_image D (fun z => cost z.1 z.2 a) ne
      exact ⟨x,fun _ => ⟨(mem_filter.mp hx).2,fun i j h =>
        top (i,j) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩⟩
    exact ⟨Classical.arbitrary _,fun e => (m e).elim⟩
  choose x hx using pick
  exact ⟨fun a => (x a).1,fun a => (x a).2,hx⟩

theorem scoredMax (dates : calendar s bs)
    (U : DrawRanks n → Tape → Finset (Archive n)) (V : Finset (Archive n))
    (W : DrawRanks n → Tape → Archive n → ℚ) (bound : Archive n → ℚ)
    (sub : ∀ v t,U v t ⊆ V) (nn : ∀ u∈V,0≤bound u)
    (high : ∀ v t, ∀ u∈U v t,W v t u ≤ bound u)
    (quiet : ∀ u∈V,∀ d,d∉bs → u.masks d=[])
    (fit : ∀ v t,∀ u∈U v t,u.masks=fullMask v bs u.tracks) :
    avg (fun v => avg (fun t => ∑ u∈U v t,W v t u)) ≤ ∑ u∈V,bound u * markedRate bs u := by
  rw [avgSwap]
  refine le_trans (b:=avg (fun _ : Tape => ∑ u∈V,bound u * markedRate bs u)) ?_
    (by rw [avgConst])
  apply avgMono
  intro t
  refine le_trans ?_ (scored dates (fun v => U v t) V bound (fun v => sub v t)
    nn quiet (fun v => fit v t))
  exact avgMono fun v => sum_le_sum (high v t)
#print axioms maximize
#print axioms scoredMax
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
