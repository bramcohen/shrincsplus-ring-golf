import Uniform2754IncompleteGuardSize
import Uniform2754IncompleteGuard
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
namespace GuardTile
abbrev Tile := Site × Bool × Bool

def tile (v : Role) (b : Bool) : Tile :=
  if v.lag = 0 then (siteAt v.offset,direction v 0,direction v 1)
  else
    let z := v.offset + 2049*b.toNat
    (siteAt (z/2), decide (z%2=1),direction v 0)

def decode (y : Tile) : Role × Bool :=
  if y.1 = 0 ∨ y.1 = 1024 ∨ y.1 = 1025 then
    (⟨0,y.1.val,[y.2.1,y.2.2]⟩,false)
  else (⟨1,(step y.1 y.2.1).val,[y.2.2]⟩, decide (1025 < y.1.val))

variable {v : Role} {b : Bool}

theorem cases44 (h : allowed 44 v) :
    (v.lag = 0 ∧ (v.offset = 0 ∨ v.offset = 1024 ∨ v.offset = 1025) ∧ v.bits.length = 2) ∨
    (v.lag = 1 ∧ (v.offset = 1024 ∨ v.offset = 1025 ∨ v.offset = 1026) ∧ v.bits.length = 1) := by
  obtain ⟨l,len,off⟩ := h
  by_cases e : v.lag = 0
  · rw [e] at off
    norm_num [size] at off
    omega
  rw [show v.lag = 1 by omega] at off
  norm_num [size] at off
  omega

theorem decodeTile (ok : allowed 44 v) (hb : v.lag = 0 → b = false) :
    decode (tile v b) = (v,b) := by
  rcases v with ⟨l,x,bits⟩
  have cs := cases44 ok
  dsimp only at cs hb
  rcases cs with ⟨rfl,h,len⟩ | ⟨rfl,h,len⟩
  · have := hb rfl
    subst b
    obtain ⟨u,w,rfl⟩ := List.length_eq_two.mp len
    rcases h with rfl|rfl|rfl <;> rfl
  cases bits with
  | nil => simp at len
  | cons u xs =>
    have eq : xs = [] := by simpa using len
    subst xs
    let a := siteAt ((x + 2049*b.toNat)/2)
    let c := decide ((x + 2049*b.toNat)%2=1)
    have facts : ¬(a = 0 ∨ a = 1024 ∨ a = 1025) ∧ ((step a c).val : ℤ) = x ∧
        decide (1025 < a.val) = b := by
      unfold a c
      rcases h with rfl|rfl|rfl <;> cases b <;> decide +kernel
    change decode (a,c,u) = _
    simp only [decode,if_neg facts.1,facts.2.1,facts.2.2]

theorem mid (ok : allowed 44 v) (b : Bool) :
    step (tile v b).1 (tile v b).2.1 = loc 44 v 45 := by
  rcases v with ⟨l,x,bits⟩
  have cs := cases44 ok
  dsimp only at cs
  rcases cs with ⟨rfl,_,_⟩ | ⟨rfl,h,_⟩
  · rfl
  change step (siteAt ((x + 2049*b.toNat)/2)) (decide ((x + 2049*b.toNat)%2=1)) = siteAt x
  rcases h with rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem last (ok : allowed 44 v) (b : Bool) :
    (tile v b).2.2 = turnAt 44 v 45 := by
  rcases v with ⟨l,x,bits⟩
  have cs := cases44 ok
  dsimp only at cs
  rcases cs with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> rfl

def finish (y : Tile) (r : Rank) : End := ⟨y.1,y.2.1,y.2.2,column r⟩

def target (bs : List Bool) (r : Rank) : End :=
  ⟨siteAt 0,direction (origin bs) 0,direction (origin bs) 1,column r⟩

theorem supply (ok : allowed 44 v) (b : Bool) {bs : List Bool} {u w : Rank} {i : Fin 4}
    (h : guardCheck 44 bs v u w i) :
    Masks.supplies (finish (tile v b) w) (target bs u) i := by
  have m : (finish (tile v b) w).mid = loc 44 v 45 := mid ok b
  have l : (finish (tile v b) w).v = turnAt 44 v 45 := last ok b
  unfold Masks.supplies
  unfold guardCheck at h
  split_ifs at h ⊢
  · simp only [GuardS,End.leaf,End.sib,m,l]
    exact h
  · rw [GuardT,End.leaf,End.sib,m,l]
    exact h
  rcases h with ⟨le,h⟩ | h
  · left
    rw [GuardR,m]
    have z : v.lag = 0 := by omega
    have opp : (finish (tile v b) w).opp = step (loc 44 v 44) (!(turnAt 44 v 44)) := by
      rcases v with ⟨j,x,xs⟩
      dsimp only at z
      subst j
      rfl
    rw [opp]
    exact h
  right
  rw [GuardX,m]
  exact h

theorem guard {s : Finset (Fin n)} {d : DrawRanks n} {e : Shape n}
    (ok : satisfied 44 s d e) (allowedAll : ∀ i ∈ s, allowed 44 (e.2 i)) (branch : s → Bool) :
    Guard (fun i : s => finish (tile (e.2 i.val) (branch i)) (d.2 i.val)) (target e.1 d.1) := by
  apply (Masks.splitGuard _ _).mpr
  intro a
  obtain ⟨i,hi,h⟩ := ok.1 (.last a) trivial
  exact ⟨⟨i,hi⟩,supply (allowedAll i hi) _ h⟩

#print axioms guard
#print axioms decodeTile
end GuardTile
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
