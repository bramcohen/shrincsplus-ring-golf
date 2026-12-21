import Uniform2754ChainLateProofDpCell
import Uniform2754ChainLateProofDpInitial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

abbrev Seed (n : ℕ) := Site × Finset (Fin n)

def seedOf (x : Ticket) (y : Bucket n) : Seed n :=
  ((Event.path k x).site 0,initialSet k x y)

def seedCell (j : ℕ) (s : Seed n) : Cell n j :=
  ⟨fun x => (Event.path k x).site 0 = s.1,
    fun i v => (Event.path k v).site 0 = s.1 ↔ i ∈ s.2,
    fun _ => (∅,∅),fun _ => ∅⟩

theorem seed_inside (s : Seed n) (x : Ticket) (y : Bucket n) :
    inside (seedCell k j s).target (seedCell k j s).lane x y ↔ seedOf k x y = s := by
  change ((Event.path k x).site 0 = s.1 ∧
    ∀ i, (Event.path k (y i)).site 0 = s.1 ↔ i ∈ s.2) ↔ _
  constructor
  · rintro ⟨hx,hy⟩
    apply Prod.ext hx
    ext i
    simpa [seedOf,initialSet,selectedSet,together,hx] using hy i
  · rintro rfl
    refine ⟨rfl,fun i => ?_⟩
    change together k x (y i) 0 ↔ i ∈ initialSet k x y
    exact ⟨fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩,fun h => (Finset.mem_filter.mp h).2⟩

theorem seed_start (d : Sample n j) :
    withinCell 0 (seedCell k j (seedOf k d.1 d.2.1)) d :=
  ⟨(seed_inside k _ _ _).mpr rfl,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem seed_sum (j : ℕ) (B : Finset (Seed n)) (f : ℕ → ℚ) (nn : ∀ i, 0 ≤ f i) :
    (∑ s ∈ B, boxMass (seedCell k j s).target (seedCell k j s).lane * f s.2.card) ≤
      ∑ i ∈ range (n+1), (n.choose i : ℚ) *
        ((1 / (Event.width k : ℚ)) ^ i * (1 - 1 / (Event.width k : ℚ)) ^ (n-i) * f i) := by
  let F := fun (x : Ticket) (y : Bucket n) => f (initialSet k x y).card
  refine (disjoint_boxes B (fun s => (seedCell k j s).target)
    (fun s => (seedCell k j s).lane) (fun s => f s.2.card) F
    (fun _ _ => nn _) ?_ ?_).trans ?_
  · intro x y b _ hb c _ hc
    exact ((seed_inside k b x y).mp hb).symm.trans ((seed_inside k c x y).mp hc)
  · intro x y b _ hb
    rw [←(seed_inside k b x y).mp hb]
    exact le_rfl
  · unfold F
    simp_rw [initial_average k _ f n,avgConst]
    exact le_rfl

#print axioms seed_sum
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
