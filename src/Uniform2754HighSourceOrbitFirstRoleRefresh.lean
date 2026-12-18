import Uniform2754HighSourceOrbitFirstRoleCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
open Paths
abbrev Rank := _root_.Alias29.Digest.Ranks
def agree (d : ℕ) (u v : Rank) :=
  ∀ i : Fin 11,i.val < d → (splitRanks u).1 i=(splitRanks v).1 i

def loose (d : ℕ) (P : Ticket → Prop) :=
  ∀ x y : Ticket,x.1=y.1 → agree d x.2 y.2 → P x → P y

def refresh (d : ℕ) (u v : Rank) : Rank :=
  splitRanks.symm ((fun i => if i.val < d then (splitRanks u).1 i else (splitRanks v).1 i),
    (splitRanks v).2)

theorem revertRank (d : ℕ) (u v : Rank) :
    refresh d (refresh d u v) (refresh d v u) = u := by
  apply splitRanks.injective
  simp only [refresh,Equiv.apply_symm_apply]
  refine Prod.ext ?_ rfl
  funext i
  by_cases e : i.val < d <;> simp [e]

def rerank (d : ℕ) (x : Ticket) (v : Rank) : Ticket := (x.1,refresh d x.2 v)

theorem agreeRefresh (d : ℕ) (x v : Rank) : agree d (refresh d x v) x := by
  intro i h
  unfold refresh
  rw [Equiv.apply_symm_apply]
  exact if_pos h

theorem looseEquiv {d : ℕ} {P : Ticket → Prop} (free : loose d P)
    (x y : Ticket) (e : x.1=y.1) (q : agree d x.2 y.2) : P x ↔ P y :=
  ⟨free x y e q, free y x e.symm (fun i h => (q i h).symm)⟩

theorem stable {d : ℕ} {P : Ticket → Prop} (free : loose d P) (x : Ticket) (v : Rank) :
    P (rerank d x v) ↔ P x := by
  unfold rerank
  apply looseEquiv free
  · rfl
  exact agreeRefresh d x.2 v

def exchange (d : ℕ) (x : Ticket × Rank) := (rerank d x.1 x.2,refresh d x.2 x.1.2)
theorem twice (d : ℕ) : Function.Involutive (exchange d) := by
  rintro ⟨⟨x,u⟩,v⟩
  simp only [exchange,rerank,revertRank]

theorem swapIntegral {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → ℚ) : avg (fun x => avg (f x)) = avg (fun z : X × Y => f z.1 z.2) := by
  unfold avg
  rw [←sum_div,div_div,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_comm]

theorem rankAverage {X : Type} [Fintype X] {P : X → Prop} {Y : Type} [Fintype Y]
    [Nonempty Y] (F : X → ℚ) (u : X × Y → X × Y)
    (back : Function.Involutive u) (keeps : ∀ z,P (u z).1 ↔ P z.1) :
    avg (fun x => Masks.ind (P x) * F x) =
    avg (fun x => Masks.ind (P x) * avg (fun y => F (u (x,y)).1)) := by
  let e : X × Y ≃ X × Y := back.toPerm
  have left : avg (fun x => Masks.ind (P x)*F x) =
      avg (fun z : X × Y => Masks.ind (P z.1)*F z.1) := by
    rw [←swapIntegral (fun x (_ : Y) => Masks.ind (P x)*F x)]
    simp_rw [avgConst]
  rw [left]
  simp_rw [←Return.avgMultiple]
  rw [swapIntegral]
  unfold avg
  rw [←Equiv.sum_comp e]
  exact congrArg (fun x : ℚ => x / _) (sum_congr rfl fun z _ => by
    change Masks.ind (P (u z).1) * F (u z).1 = _
    rw [keeps])

theorem redraw {d : ℕ} {P : Ticket → Prop} (free : loose d P) (F : Ticket → ℚ) :
    avg (fun x => Masks.ind (P x)*F x) =
      avg (fun x => Masks.ind (P x)*avg (fun v => F (rerank d x v))) :=
  rankAverage F (exchange d) (twice d) (fun z => stable free z.1 z.2)
#print axioms redraw
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
