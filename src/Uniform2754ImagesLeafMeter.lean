import Uniform2754ImagesLeafRun
import Uniform2754ImagesMaximum
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5500
set_option exponentiation.threshold 600
theorem splitSize (n t : ℕ) (l r : Fin n → Label) :
    let a := extensions n t
    (cache ((a+1)/2) l).length + (cache (a/2) r).length = a := by
  have := extensions_bound n t
  simp only [cache,List.length_map,List.length_take,List.length_finRange]
  omega

variable (h : Table) (w : Width) (p : Position)
def sideLength (i : Fin 128) (x : Base) (t : ℕ) :=
  let a := extensions 5 t
  let l := cache ((a+1)/2) (buildQuarter h p i x false)
  let r := cache (a/2) (buildQuarter h p i x true)
  8*(l.length+r.length) + 8*(halfCache h w p i x t).length

theorem sideSize (i : Fin 128) (x : Base) (t : ℕ) (e : t ≤ HSize w) :
    sideLength h w p i x t = halfDemand t + 8*t := by
  dsimp only [sideLength,halfDemand]
  rw [splitSize 5 t]
  simp only [halfCache,cache,List.length_map,List.length_take,List.length_finRange,min_eq_left e]

variable (o : Fin 64) (x : Base × Base)
def leafWork (t : ℕ) :=
  let a := extensions (HSize w) t
  sideLength h w p (sub o 0) x.1 ((a+1)/2) + sideLength h w p (sub o 1) x.2 (a/2)

theorem leafMeter (t : ℕ) : leafWork h w p o x t = under w t := by
  dsimp only [leafWork,under]
  have := extensions_bound (HSize w) t
  rw [sideSize _ _ _ _ _ _ (by omega),sideSize _ _ _ _ _ _ (by omega)]
  omega
#print axioms leafMeter
end
end Uniform2754.Calls.Wire.Opening
