import Uniform2754IncompleteMarkerSplit
import Uniform2754IncompletePositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Uniform2754.IncompleteRows (Roots)
set_option maxHeartbeats 2200000

def marksFor (s : Finset (Fin n)) := insert ∅ (pairs s)

def markWeight (R : Roots) (D : Fin n → Option Spot) (u : Finset (Fin n)) : ℚ :=
  ∏ i ∈ u, labelPrice R u.card (stamp D i)

def roleWeight (R : Roots) (k : Fin 3) (B t : ℕ) (u s : Finset (Fin n)) (e : Shape n) : ℚ :=
  (1 / 2^e.1.length : ℚ) * (∏ i ∈ s, fee t (B+(e.2 i).lag) (e.2 i).bits) *
    (∏ i ∈ u, lagPrice R u.card (t+11-B) (e.2 i).lag) *
    probability (fun d => selected k B s d e)

def roleSum (R : Roots) (k : Fin 3) (B t : ℕ) (u : Finset (Fin n)) : ℚ :=
  ∑ s ∈ univ.filter (fun s : Finset (Fin n) => s.Nonempty),
    ∑ e ∈ inventory B s, if u ∈ marksFor s then roleWeight R k B t u s e else 0

def labelFactor (R : Roots) (B t : ℕ) (D : Fin n → Option Spot) (u : Finset (Fin n)) :=
  markWeight R D u / 2^((B-(t+11))*(u.card-1))

theorem oneShape (R : Roots) (k : Fin 3) (B t : ℕ) (D : Fin n → Option Spot)
    (s : Finset (Fin n)) (e : Shape n) :
    shapePrice k B t s e (separated R B t D e) =
      ∑ u ∈ marksFor s, labelFactor R B t D u * roleWeight R k B t u s e := by
  have none : (∅ : Finset (Fin n)) ∉ pairs s := by simp [pairs]
  rw [shapePrice,show 1 + ∑ u ∈ pairs s, separated R B t D e u =
      ∑ u ∈ marksFor s, separated R B t D e u by
        rw [marksFor,sum_insert none]; simp [separated],mul_sum,sum_mul]
  exact sum_congr rfl fun u _ => by
    unfold separated labelFactor roleWeight markWeight
    ring

theorem regroupMarkers (R : Roots) (k : Fin 3) (B t : ℕ) (D : Fin n → Option Spot) :
    positiveFold k B t (fun _ => separated R B t D) =
      ∑ u : Finset (Fin n), labelFactor R B t D u * roleSum R k B t u := by
  unfold positiveFold roleSum
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ.filter (fun s : Finset (Fin n) => s.Nonempty))]
  apply sum_congr rfl
  intro s _
  rw [sum_comm (s:=univ) (t:=inventory B s)]
  apply sum_congr rfl
  intro e _
  rw [oneShape]
  simp_rw [mul_ite,mul_zero]
  simp

#print axioms regroupMarkers

def marksAt (R : Roots) (D : Fin n → Option Spot) (r : ℕ) :=
  ∑ u ∈ univ.filter (fun u : Finset (Fin n) => u.card = r), markWeight R D u

theorem noSingleton (R : Roots) (k : Fin 3) (B t : ℕ) {u : Finset (Fin n)} (h : u.card = 1) :
    roleSum R k B t u = 0 := by
  have no (s : Finset (Fin n)) : u ∉ marksFor s := by
    intro m
    rcases mem_insert.mp m with rfl | v
    · simp at h
    have := (mem_filter.mp v).2
    omega
  simp [roleSum,no]

theorem degreeBound (R : Roots) (k : Fin 3) (B t : ℕ) (D : Fin n → Option Spot)
    (V : ℕ → ℚ) (nn : ∀ r, 0 ≤ V r)
    (sumBound : ∀ u : Finset (Fin n), u.card ≠ 1 → roleSum R k B t u ≤ V u.card) :
    positiveFold k B t (fun _ => separated R B t D) ≤
      ∑ r ∈ range (n+1), V r / 2^((B-(t+11))*(r-1)) * marksAt R D r := by
  rw [regroupMarkers]
  have maps (u : Finset (Fin n)) (_ : u ∈ (univ : Finset (Finset (Fin n)))) :
      u.card ∈ range (n+1) := by
    have z := card_le_univ u
    rw [Fintype.card_fin] at z
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_le_sum fun r _ => ?_
  rw [marksAt,mul_sum]
  refine sum_le_sum fun u hu => ?_
  have v : roleSum R k B t u ≤ V u.card := by
    by_cases one : u.card = 1
    · rw [noSingleton R k B t one]; exact nn _
    exact sumBound u one
  rw [← (mem_filter.mp hu).2]
  refine le_trans (mul_le_mul_of_nonneg_left v (by
    unfold labelFactor markWeight labelPrice; positivity)) ?_
  unfold labelFactor
  exact le_of_eq (by ring)

#print axioms degreeBound
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
