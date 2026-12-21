import Uniform2754ChainRepairGapBands
import Uniform2754ChainRepairGapPrefixBound

/-! Interior right endpoints uniquely determine a tile on either reflected half. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Half
open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
noncomputable section

def grid (rev : Bool) : Band Tile := if rev then sides.flip 2048 else sides

def radius (b : ℕ) := b - (b &&& (b-1))

def marker (rev : Bool) (b : ℤ) : Tile :=
  let t := radius b.toNat
  let j := 10 - t.log2
  let k : ℤ := (b.toNat / (2*t) : ℕ)
  (j, if rev then size j - k else k)

theorem decode :
    ∀ j : Fin 11, ∀ k : Fin ((size j.val).toNat+1), ∀ rev : Bool,
    let z : Tile := (j.val,k.val)
    let b := (grid rev).right z
    b < 2048 → z = marker rev b := by
  decide +kernel

theorem unique (rev : Bool) {stop b : ℤ} (lt : stop < 2048) (hb : b ≤ stop)
    {z : Tile} (hz : ((grid rev).side stop).allowed z)
    (e : ((grid rev).side stop).right z = b) : z = marker rev b := by
  have h : sides.allowed z := by
    have hz' : (grid rev).allowed z := hz.1
    cases rev <;> exact hz'
  rcases z with ⟨j,k⟩
  change j < 11 ∧ 0 ≤ k ∧ k ≤ size j at h
  change (grid rev).right (j,k) = b at e
  subst b
  have d := decode ⟨j,h.1⟩ ⟨k.toNat,by dsimp; omega⟩ rev
  simpa [Int.toNat_of_nonneg h.2.1] using d (by simpa [Int.toNat_of_nonneg h.2.1] using hb.trans_lt lt)

theorem marker_left : ∀ b : Fin 2048, ∀ rev : Bool, 0 < b.val →
    ((grid rev).left (marker rev b.val)) = ((b.val - 2*radius b.val : ℕ) : ℤ) := by
  decide +kernel

#print axioms unique
#print axioms marker_left
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Half
