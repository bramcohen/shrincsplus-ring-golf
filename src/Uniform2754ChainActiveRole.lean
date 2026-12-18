import Uniform2754ChainActiveCheck
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
attribute [local instance] kindFinite

abbrev Profile := ℕ → ℕ
def role (r : ℕ) : Profile := fun i =>
  match r with
  | 1 => if i=0 then 2 else 1
  | 2 => if i=0 then 0 else if i=1 then 2 else 1
  | 5 => if i=2 then 4 else 0
  | 6 => if i=3 then 4 else 0
  | _ => 1

def combine (d : Fin 4) (a b c e : ℚ) : ℚ :=
  match d.val with
  | 0 => 8*a-(c+e)
  | 1 => 8*b-e
  | 2 => 4*c+2*e
  | _ => 4*e

def Lin (d : Fin 4) (F : Profile → ℚ) :=
  4*F (spike d) = combine d (F (role 1)) (F (role 2)) (F (role 5)) (F (role 6))

theorem linAt (d : Fin 4) {i : ℕ} (h : i<4) : Lin d (fun f => f i) := by
  fin_cases d <;> interval_cases i <;> unfold Lin <;> norm_num [role,combine,spike]

theorem linSum {J : Type} (d : Fin 4) (S : Finset J) (F : J → Profile → ℚ)
    (h : ∀ x ∈ S, Lin d (F x)) : Lin d (fun f => ∑ x ∈ S, F x f) := by
  unfold Lin at *
  rw [mul_sum,sum_congr rfl (fun x hx => h x hx)]
  fin_cases d <;> simp [combine,mul_sum,sum_add_distrib,sum_sub_distrib]

theorem linMul (d : Fin 4) (a : ℚ) {F : Profile → ℚ} (h : Lin d F) :
    Lin d (fun f => F f*a) := by
  unfold Lin at *
  rw [←mul_assoc,h]
  fin_cases d <;> simp [combine] <;> ring

theorem linZero (d : Fin 4) : Lin d (fun _ => 0) := by fin_cases d <;> simp [Lin,combine]

variable {J : Type} [Fintype J] [DecidableEq J]
def entries (u b : ℕ) (c : Kind) (adjust : Profile) (S : Finset ℕ)
    (y : Kind) (t : ChainMask.Quad) : ℕ :=
  ∑ k : Options u b c,
    ChainMask.column (Paths.cap b) (Paths.vec b) (channel (move k).run) t *
      (scalar false false 0 S c y (move k) * adjust (move k).shape.first)

def basisGrid (u b : ℕ) (s : J → Kind) (x : J) (f : Profile) : Integral :=
  fun S a c j => ∑ y : J → Kind, if population y .one=a ∧ population y .two=c then
    ∑ t ∈ _root_.Alias29.Transform.box (ChainMask.top (Paths.cap b)),
      ChainMask.weight (Paths.cap b) (Paths.vec b) (fun z => bin (Paths.radix b) z j) t *
        ((∏ r, entries u b (s r) (if r=x then f else role 0) S (y r) t:ℕ):ℤ)
    else 0

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}
def roleGrid (u b : ℕ) (s : H → Kind) (P : Finset H) (x : ↥P) (f : Profile) :=
  basisGrid u b (fun j : ↥P => s j.val) x f

theorem slotSmall {c : Kind} (k : Options u b c) : (move k).shape.first < 4 := by
  have v : move k ∈ choices u b c := List.get_mem ..
  have on : (move k).shape ≠ .dark := k.property
  obtain ⟨r,m,e⟩ := List.mem_map.mp v
  rw [←e] at on ⊢
  change r.first < 4
  split at m
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact Nat.zero_lt_succ _
  rcases List.mem_cons.mp m with rfl|m
  · contradiction
  rcases List.mem_append.mp m with m|m
  all_goals
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp m
    have z := List.mem_range.mp (List.mem_filter.mp hi).1
    simp only [inRuns,List.mem_cons,List.mem_map] at h
    rcases h with rfl|rfl|⟨_,_,e⟩
    · exact z
    · exact z
    rw [←e];exact z

theorem linEntry (u b : ℕ) (c : Kind) (S : Finset ℕ) (y : Kind)
    (t : ChainMask.Quad) (d : Fin 4) :
    Lin d (fun f => (entries u b c f S y t:ℚ)) := by
  simp only [entries,Nat.cast_sum,Nat.cast_mul]
  apply linSum
  intro k _
  simp only [←mul_assoc]
  rw [show (fun f : Profile => (ChainMask.column (Paths.cap b) (Paths.vec b) (channel (move k).run) t:ℚ) *
        scalar false false 0 S c y (move k) * f (move k).shape.first) =
      (fun f : Profile => (f (move k).shape.first:ℚ) *
        ((ChainMask.column (Paths.cap b) (Paths.vec b) (channel (move k).run) t:ℚ) *
        scalar false false 0 S c y (move k))) by funext;ring]
  exact linMul d _ (linAt d (slotSmall k))

#print axioms linEntry
end
end Uniform2754.ChainActive
