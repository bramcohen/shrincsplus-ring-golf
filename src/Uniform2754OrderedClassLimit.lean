import Uniform2754HighEndpointLink
import Uniform2754OrderedLoadIndex

/-! On the endpoint cells, rounding an already promoted load does nothing.
Consequently a comparison across all pairs with the same load is diagonal. -/
namespace Uniform2754.PriceBridge.OrderedClass
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def index (j e : ℕ) := if j + 1 ≤ 32 then OrderedLoad.indexLoad (e+1) else e+1

theorem fixed {k : Fin 3} {e j : ℕ} {m : Fin 9} (cell : Link.Cell k e j m) :
    index j e = e+1 := by
  unfold index
  split
  · rename_i hj
    rcases cell.1 with ⟨⟨i,_,active,rfl⟩,_,_⟩ | ⟨_,lo,_⟩
    · have bounds := activeSmall active
      unfold fineDest fineEnd OrderedLoad.indexLoad
      split_ifs <;> omega
    · omega
  · rfl

theorem same_load {k : Fin 3} {e f j : ℕ} {m : Fin 9} (a : Link.Cell k e j m)
    (b : Link.Cell k f j m) (eq : index j e = index j f) : e = f := by
  rw [fixed a,fixed b] at eq
  exact Nat.succ.inj eq

def scale (k : Fin 3) (j e : ℕ) := Link.cellWeight k e j * Load.unitCap k * (1025*1024)
def allowance (k : Fin 3) (j mv e : ℕ) : ℚ :=
  ((EndTable.endTicks k.val (e+1) j mv - 1 : ℕ) : ℚ)

theorem scale_nn (k : Fin 3) (j e : ℕ) : 0 ≤ scale k j e := by
  have hw : 0 ≤ Link.cellWeight k e j := by
    unfold Link.cellWeight
    split <;> exact weightBy_nonneg _ _ _
  exact mul_nonneg (mul_nonneg hw (Load.capPos k)) (by norm_num)

/-- The exact largest permitted price at positive weight. The zero-weight
case can use any proven ceiling, since it contributes nothing. -/
def limit (fallback : Fin 3 → ℕ → ℕ → ℕ → ℚ) (k : Fin 3) (j mv e : ℕ) :=
  if scale k j e = 0 then fallback k j mv e else allowance k j mv e / scale k j e

theorem cross (fallback : Fin 3 → ℕ → ℕ → ℕ → ℚ) (k : Fin 3)
    (j mv e f : ℕ) (m : Fin 9) (hm : m.val = mv) (a : Link.Cell k e j m)
    (b : Link.Cell k f j m) (eq : index j e = index j f) :
    Link.cellWeight k e j * (Load.unitCap k * limit fallback k j mv e) * (1025*1024) ≤
      ((EndTable.endTicks k.val (f+1) j m.val - 1 : ℕ) : ℚ) := by
  obtain rfl := same_load a b eq
  subst mv
  change _ ≤ allowance k j m.val e
  rw [show Link.cellWeight k e j * (Load.unitCap k * limit fallback k j m.val e) * (1025*1024)
      = limit fallback k j m.val e * scale k j e by unfold scale; ring]
  unfold limit
  split
  · rename_i hz
    rw [hz,mul_zero]
    unfold allowance
    positivity
  · rename_i hz
    rw [div_mul_cancel₀ _ hz]

#print axioms cross
end
end Uniform2754.PriceBridge.OrderedClass
