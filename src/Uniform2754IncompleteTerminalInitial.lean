import Uniform2754IncompleteTerminalTag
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
namespace Terminal
open _root_.Uniform2754.IncompleteWord (live push center)
open _root_.Uniform2754.IncompleteEndFold (ordered)
variable {X Y : Type}

def seed (fee : ℚ≥0) : FamilyOf Unit where
  items := {()}
  read _ := ⟨15,0,0,fee⟩
  small _ _ := (by decide : 15 < 16)

def Chain (X : Type) : ℕ → Type
  | 0 => Unit
  | k+1 => X × Chain X k

def incoming (D : Outcomes X) (fee : ℚ≥0) : (k : ℕ) → FamilyOf (Chain X k)
  | 0 => seed fee
  | k+1 => (incoming D fee k).more D false

theorem morePlain (A : FamilyOf Y) (D : Outcomes X) (M I R : ℕ) :
    (A.more D false).mass M I R =
      push D.law 0 1 (fun m i => A.mass m i R) M I :=
  (pushTrace A.items A.read A.small D false M I R (Nat.zero_le _)).symm

theorem incomingEq (D : Outcomes X) (p : ℕ → ℚ≥0) (law : D.law = live p 0)
    (fee : ℚ≥0) (k M I R : ℕ) :
    (incoming D fee k).mass M I R =
      if R = 0 then _root_.Uniform2754.IncompleteWord.start p fee 0 k M I else 0 := by
  induction k generalizing M I with
  | zero =>
    change (seed fee).mass M I R = _
    simp only [FamilyOf.mass,distribution,seed,sum_singleton,Trace.atState,
      _root_.Uniform2754.IncompleteWord.start,_root_.Uniform2754.IncompleteWord.center]
    by_cases h : R = 0 <;> simp [h,eq_comm]
  | succ k ih =>
    change ((incoming D fee k).more D false).mass M I R = _
    rw [morePlain,law,_root_.Uniform2754.IncompleteWord.start]
    simp_rw [ih]
    by_cases h : R = 0
    · simp only [if_pos h]
    simp [h,push]

#print axioms incomingEq
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
