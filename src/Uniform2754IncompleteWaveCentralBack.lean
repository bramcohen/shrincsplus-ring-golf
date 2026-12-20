import Uniform2754IncompleteWaveGroupBack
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
variable {k : Fin 3} {B i g : ℕ} {bs : List Bool} {v : Role} {inner : Bool}

def CentralBack (k : Fin 3) (B : ℕ) (bs : List Bool) (i : ℕ) (inner : Bool)
    (v a : Role) :=
  ∃ d ≤ inner.toNat, MarkBack k B bs i d inner.toNat v a

theorem centralBackMass (lo : B ≤ i) (time : i+1+g=B+4) (opt : inner = true → 0 < g)
    (hi : i+1 ≤ 36) :
    MassBound (CentralBack k B bs i inner v)
      (((Test.central (i+1-B) inner (i+1)).point True : ℚ) * roleMass v) := by
  intro D h
  rcases D.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · rw [empty,sum_empty]
    unfold roleMass
    positivity
  obtain ⟨d,le,r,x,_,mark,land,_⟩ := h a ha
  obtain ⟨age,more⟩ := centralGap time land opt mark le
  cases inner
  · have bound := singleBackMass (k:=k) (bs:=bs) (v:=v) (d:=0) lo time (by omega) 0
    have price : (1/512 : ℚ) ≤ ((Test.central (i+1-B) false (i+1)).point True : ℚ) := by
      by_cases e : i+1 ≤ 35
      · norm_num [Test.point,show i+1-35 = 0 by omega]
      norm_num [Test.point,show i+1-35 = 1 by omega]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right price (by unfold roleMass; positivity))
    apply bound
    intro u hu
    obtain ⟨j,hj,m⟩ := h u hu
    have z : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact m
  have ten := more rfl
  have left := singleBackMass (k:=k) (bs:=bs) (v:=v) (d:=0) lo time (by omega) 1
  have right := singleBackMass (k:=k) (bs:=bs) (v:=v) (d:=1) lo time (by omega) 1
  have bound := massUnion left right
  refine le_trans (bound D ?_) ?_
  · intro u hu
    obtain ⟨j,hj,m⟩ := h u hu
    change j ≤ 1 at hj
    interval_cases j
    · exact Or.inl m
    exact Or.inr m
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold roleMass; positivity)
  norm_num [Test.point]

#print axioms centralBackMass
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
