import Alias29PinDistance
import Alias29PinProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Paths PhysicalRanks Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
def target (f : FrameOf) (j : ℕ) (x : ℤ) : Site :=
  let z := if f.reverse then size j*f.site.val+(size j-1)-(1024+x) else size j*f.site.val+(1024+x)
  ⟨(z%2049).toNat,by omega⟩
theorem locate {f : FrameOf} {j : ℕ} {x : ℤ} {y : Site} (h : f.atSite j y (1024+x)) :
    y = target f j x := by
  have := y.isLt
  apply Fin.ext
  cases e : f.reverse <;> simp only [FrameOf.atSite,orient,target,e,Geometry.same,Bool.false_eq_true,↓reduceIte] at h ⊢ <;> omega
theorem unchangedSite (a : Path) (c : Column) {i : ℕ} (h : i ≤ 44) :
    (completePath a c).site i = a.site i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [(completePath a c).follows,a.follows,ih (by omega)]
    have e : (completePath a c).dir i = a.dir i := if_pos (by omega : i < 44)
    rw [e]
theorem markerPin {H : Type} {a : H → Path} {c : H → Column} {t j : ℕ} {x : ℤ} {f : FrameOf} {k : H}
    (e : f.marker (paths fun h => completePath (a h) (c h)) t j x k) (l : t+j ≤ 44) :
    (a k).site (t+j) = target f j x := by
  rw [← unchangedSite (a k) (c k) l]
  exact locate e.2.2
theorem limits {a w : Path} {s i r j : ℕ} {x : ℤ} {rev : Bool} (hs : s ≤ i)
    (rel : Released a w s r)
    (m : FrameOf.marker ⟨Sibling w i,rev⟩ (unitTape a) (i+1) j x ()) :
    (r ≤ 4 → 8 ≤ i+1-s+j) ∧ (r ≤ 2 → 9 ≤ i+1-s+j) ∧ (r ≤ 1 → 10 ≤ i+1-s+j) := by
  have e := markerAge hs rel m
  have bound (n : ℕ) (h : i+1-s+j ≤ n) :=
    e.trans_le (Int.mul_le_mul_of_nonneg_left (size_mono h) (by omega))
  refine ⟨?_,?_,?_⟩ <;> intro h <;> by_contra q
  · have : 1024 < ((r:ℤ)+1)*128 := bound 7 (by omega)
    omega
  · have : 1024 < ((r:ℤ)+1)*256 := bound 8 (by omega)
    omega
  · have : 1024 < ((r:ℤ)+1)*512 := bound 9 (by omega)
    omega
#print axioms markerPin
#print axioms limits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
