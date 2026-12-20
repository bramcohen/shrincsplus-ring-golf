import Uniform2754IncompleteWaveGridSpan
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
variable {k : Fin 3} {B i d g : ℕ} {inner : Bool} {v : Role} {bs : List Bool}

def BandBack (k : Fin 3) (B : ℕ) (bs : List Bool) (i : ℕ) (inner : Bool)
    (d : ℕ) (v a : Role) :=
  ∃ u ≤ d, ∃ x, x < size u ∧ (∃ z ∈ grid inner d, gridSite inner d z = (u,x)) ∧
    MarkBack k B bs i u x v a

theorem bandBackMass (lo : B ≤ i) (time : i+1+g=B+4)
    (low : 2+inner.toNat ≤ d) (top : d ≤ 8) :
    MassBound (BandBack k B bs i inner d v) (widthPrice d * roleMass v) := by
  intro D h
  rcases D.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · rw [empty,sum_empty]
    unfold widthPrice roleMass
    positivity
  obtain ⟨u,hu,x,hx,_,_,_,_,m,land,_⟩ := h a ha
  have age := (markGap time land m (hu.trans top) (.inl hx)).1
  let left := GroupBack k B bs i (d-1) (gridStart inner d / 2) (edgeCount inner d) v
  let right := GroupBack k B bs i d (gridStart inner d + 1) (middleCount inner d) v
  have pick (b : Role) (hb : b ∈ D) : left b ∨ (g+v.lag ≠ 9 ∧ right b) := by
    obtain ⟨p,hp,y,hy,⟨z,hz,eq⟩,back⟩ := h b hb
    rcases gridSpan low top hz eq with ⟨rfl,l,r⟩|⟨rfl,l,r,ne⟩
    · exact .inl ⟨y,l,r,back⟩
    refine .inr ⟨?_,y,l,r,back⟩
    obtain ⟨_,_,_,mark,hit,_⟩ := back
    exact fun e => ne ((markGap time hit mark top (.inl hy)).2 e)
  have edgeFee := groupBackMass (k:=k) (bs:=bs) (v:=v) (d:=d-1)
    (L:=gridStart inner d / 2) (N:=edgeCount inner d) lo time (by omega)
  have midFee := groupBackMass (k:=k) (bs:=bs) (v:=v) (d:=d)
    (L:=gridStart inner d + 1) (N:=middleCount inner d) lo time (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (widthLe low top age)
    (by unfold roleMass; positivity))
  split
  next eq =>
    rw [add_zero]
    exact edgeFee D (fun b hb => (pick b hb).resolve_right (fun u => u.1 eq))
  rw [add_mul]
  exact massUnion edgeFee midFee D (fun b hb => (pick b hb).imp_right And.right)

#print axioms bandBackMass
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
