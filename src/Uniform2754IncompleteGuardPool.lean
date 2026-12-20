import Uniform2754IncompleteGuardRound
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
open PhysicalRanks Partial
variable {H : Type} [Fintype H] [DecidableEq H]

def active (x : Site) := x = 0 ∨ x ∈ regions 0

theorem tileActive {v : Role} (ok : allowed 44 v) (b : Bool) : active (tile v b).1 := by
  rcases v with ⟨l,x,bits⟩
  have cs := cases44 ok
  dsimp only at cs
  rcases cs with ⟨rfl,h,_⟩ | ⟨rfl,h,_⟩
  · change active (siteAt x)
    rcases h with rfl|rfl|rfl <;> unfold active <;> decide +kernel
  change active (siteAt ((x+2049*b.toNat)/2))
  rcases h with rfl|rfl|rfl <;> cases b <;> unfold active <;> decide +kernel

def siteWeight (b : Bool) (x : Site) :=
  (if b then (1:ℚ) else 6) * (Partial.side 0 b x / 4)

theorem siteNN (b : Bool) (x : Site) : 0 ≤ siteWeight b x := by
  cases b <;> unfold siteWeight Partial.side fill home away <;> split_ifs <;> norm_num

theorem siteEq {x : Site} (a : active x) :
    siteWeight (decide (x=0)) x = 1/4 := by
  rcases a with rfl|m
  · simp [siteWeight,Partial.side,fillCenter,home]
  have ne : x ≠ 0 := by rintro rfl; exact (regionEnd _).1 m
  simp [siteWeight,Partial.side,fill,home,away,ne,m]
  norm_num

def bill (y : Bits × (H → Tile)) : ℚ :=
  (∑ s : Finset H, ∏ i, siteWeight (flags s i) (y.2 i).1) *
    (guardMass (0,y.1) y.2 / 4)

theorem massNN (z : Tile) (v : H → Tile) : 0 ≤ guardMass z v := by
  unfold guardMass avg
  apply div_nonneg _ (by positivity)
  refine sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => ?_) (by positivity)
  unfold Masks.ind
  split <;> norm_num

theorem billNN (y : Bits × (H → Tile)) : 0 ≤ bill y :=
  mul_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => siteNN _ _)
    (div_nonneg (massNN _ _) (by positivity))

theorem billAt (y : Bits × (H → Tile)) (a : ∀ i, active (y.2 i).1) :
    ((1:ℚ)/4)^Fintype.card H * (guardMass (0,y.1) y.2 / 4) ≤ bill y := by
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (massNN _ _) (by positivity))
  let s := univ.filter fun i => (y.2 i).1 = 0
  refine le_trans ?_ (single_le_sum (f:=fun z : Finset H =>
    ∏ i, siteWeight (flags z i) (y.2 i).1) (fun _ _ => prod_nonneg fun _ _ => siteNN _ _) (mem_univ s))
  have eq (i : H) : flags s i = decide ((y.2 i).1 = 0) := by simp [flags,s]
  simp only [eq,siteEq (a _),prod_const,card_univ,le_refl]

theorem poolBill : ∑ y : Bits × (H → Tile), bill y = pool H := by
  unfold bill pool
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [←joint 0,Fintype.sum_prod_type,sum_comm,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [siteWeight,prod_mul_distrib,←mul_sum,←sum_div,tileWeight,avg,
    Bits,Fintype.card_prod,Fintype.card_bool]
  norm_num
  ring

#print axioms poolBill
#print axioms billAt
end GuardTile
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
