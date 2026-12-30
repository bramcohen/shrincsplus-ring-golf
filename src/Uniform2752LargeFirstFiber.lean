import Uniform2752LargeFirstOwners
import Uniform2752LargeFirstProjection

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh

variable {X A B V : Type} {q : ℕ}

def replaceAll (put : X → V → X) (x : X × (Fin q → X)) (v : Option (Fin q) → V) :=
  (put x.1 (v none),fun l => put (x.2 l) (v (some l)))

def allValues (get : X → V) (x : X × (Fin q → X)) : Option (Fin q) → V
  | none => get x.1
  | some i => get (x.2 i)

theorem shuffle [Fintype X] [Fintype V] [Nonempty V]
    (put : X → V → X) (get : X → V)
    (back : ∀ x v, put (put x v) (get x) = x) (read : ∀ x v, get (put x v) = v)
    (F : X × (Fin q → X) → ℚ) :
    (∑ x, F x) = ∑ x, avg (fun v => F (replaceAll put x v)) := by
  let D := X × (Fin q → X)
  let R := Option (Fin q) → V
  let s : D × R → D × R := fun x => (replaceAll put x.1 x.2,allValues get x.1)
  have h : Function.Involutive s := by
    rintro ⟨⟨r,a⟩,v⟩
    apply Prod.ext
    · apply Prod.ext
      · exact back r (v none)
      · funext l
        exact back (a l) (v (some l))
    · funext i
      cases i with
      | none => exact read r (v none)
      | some l => exact read (a l) (v (some l))
  have eq := Equiv.sum_comp (⟨s,s,h,h⟩ : D × R ≃ D × R) (fun x => F x.1)
  simp only [Fintype.sum_prod_type,s,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum] at eq
  unfold avg
  rw [← sum_div]
  have pos : (Fintype.card R : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (eq_div_iff pos).mpr (by rw [mul_comm]; exact eq.symm)

end Refresh

namespace Refresh
open Start InteriorFold.Bands.Boundary

variable {X A B V : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype V] [Nonempty V]
  {q : ℕ}

def keep (e : X ≃ A × B) (t : X → A) (S : Finset (Fin q))
    (F : X → (Fin q → X) → ℚ) (x : X × (Fin q → X)) : ℚ :=
  if occupiedBy e (t x.1) x.2 = S then F x.1 x.2 else 0

theorem fiber_sum (e : X ≃ A × B) (t : X → A) (S : Finset (Fin q))
    (F : X → (Fin q → X) → ℚ) :
    avg (fun r => Start.fiber e (t r) S (F r)) =
      (∑ x, keep e t S F x) / (Fintype.card (Fin q → B) : ℚ) / (Fintype.card X : ℚ) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  apply congrArg (· / (Fintype.card X : ℚ))
  rw [sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp (peel e q).symm (fun a => keep e t S F (r,a)),
    Fintype.sum_prod_type,sum_div]
  unfold Start.fiber avg
  dsimp only
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have h (y : Fin q → B) :
      occupiedBy e (t r) ((peel e q).symm (x,y)) = centerSet (t r) x := by
    simp [occupiedBy,peel]
  by_cases c : centerSet (t r) x = S <;> simp [c,keep,h]

theorem fiber_refresh (e : X ≃ A × B) (t : X → A) (S : Finset (Fin q))
    (F : X → (Fin q → X) → ℚ)
    (put : X → V → X) (get : X → V)
    (back : ∀ x v, put (put x v) (get x) = x) (read : ∀ x v, get (put x v) = v)
    (fixT : ∀ x v, t (put x v) = t x)
    (fixA : ∀ x v, (e (put x v)).1 = (e x).1) :
    avg (fun r => Start.fiber e (t r) S (F r)) =
      avg (fun r => Start.fiber e (t r) S fun a =>
        avg fun v : Option (Fin q) → V =>
          F (put r (v none)) (fun l => put (a l) (v (some l)))) := by
  rw [fiber_sum,fiber_sum,shuffle put get back read]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  have h (v : Option (Fin q) → V) :
      occupiedBy e (t (put x.1 (v none))) (fun l => put (x.2 l) (v (some l))) =
        occupiedBy e (t x.1) x.2 := by
    simp only [occupiedBy,fixT,fixA]
  by_cases c : occupiedBy e (t x.1) x.2 = S
  · simp only [keep,replaceAll,h,if_pos c]
  · simp [keep,replaceAll,h,c,avg]

end Refresh

namespace Refresh
open Contacts Paths Batch Start
open _root_.Alias29.Digest (Ticket)

theorem rerank_back (k : Fin 3) (x : Ticket) (v : Vector11) :
    rerank k (rerank k x v) (Paths.splitRanks x.2).1 = x := by
  apply (draw k).injective
  rw [draw_rerank,draw_rerank]
  rfl

theorem owner_fixed (k : Fin 3) (x : Ticket) (v : Vector11) :
    Event.owner k (rerank k x v) = Event.owner k x := by
  change (draw k (rerank k x v)).1.1 = (draw k x).1.1
  rw [same_core]

theorem fiber_ranks {q : ℕ} (k : Fin 3) (S : Finset (Fin q))
    (F : Ticket → Bucket q → ℚ) :
    avg (fun r => Start.fiber (unpackTicket k) (Event.owner k r) S (F r)) =
      avg (fun r => Start.fiber (unpackTicket k) (Event.owner k r) S fun a =>
        avg fun v : Pool (Option (Fin q)) Ranks =>
          F (rerank k r (v none)) (fun l => rerank k (a l) (v (some l)))) := by
  letI : Nonempty Vector11 := ⟨fun z => ⟨0,(Paths.limits z.val).1⟩⟩
  exact fiber_refresh (unpackTicket k) (Event.owner k) S F (rerank k)
    (fun x => (Paths.splitRanks x.2).1) (rerank_back k) (rank_rerank k)
    (owner_fixed k) (owner_fixed k)

end Refresh

#print axioms Refresh.shuffle
#print axioms Refresh.fiber_refresh
#print axioms Refresh.fiber_ranks
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
