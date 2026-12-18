import Alias29PinGroup
import Alias29WaveWitness
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {d t j lag : ℕ} {f : FrameOf}
def base (f : FrameOf) (j : ℕ) :=
  ((size j*f.site.val+(if f.reverse then -1024 else 1024))%2049).toNat
theorem offset {x : ℤ} {y : Site} (e : f.atSite j y (1024+x)) (l : 0 ≤ x) (h : x ≤ size j/2) :
    ∃ k : Fin (2^j), y.val = (base f j+k.val)%2049 := by
  let z := if f.reverse then size j-1-x else x
  have a : size j=((2^j:ℕ):ℤ) := by simp [size]
  have b := size_pos j
  have u : 0 ≤ z ∧ z < size j := by unfold z;split <;> omega
  refine ⟨⟨z.toNat,by omega⟩,?_⟩
  change y.val = (base f j+z.toNat)%2049
  have := y.isLt
  cases c : f.reverse <;>
    simp only [z,base,FrameOf.atSite,Geometry.same,orient,c,Bool.false_eq_true,↓reduceIte] at e ⊢ <;> omega
theorem outerPrice {y : Site} (ht : d ≤ t) (he : t ≤ 44)
    (hit : ∀ v ∈ S, ∃ x, 0 ≤ x ∧ x ≤ size j/2 ∧ f.atSite j ((p v).site d) (1024+x))
    (one : ∀ U ⊆ S, (∀ v ∈ U, ∀ w ∈ U, (p v).site d=(p w).site d) → Sparse p blank U d M)
    (sub : T ⊆ S) (dest : ∀ v ∈ T, (p v).site t=y)
    (delay : lag ≤ j+(t-d)) (short : lag ≤ 11) :
    Sparse p blank T t (M*(2^j/(2:ℚ)^lag)) := by
  have k (v : X) (hv : v ∈ S) : ∃ r : Fin (2^j), ((p v).site d).val=(base f j+r.val)%2049 := by
    obtain ⟨x,l,h,e⟩ := hit v hv
    exact offset e l h
  letI : Nonempty (Fin (2^j)) := ⟨⟨0,by positivity⟩⟩
  choose! r hr using k
  have old : Sparse p r S d M := by
    apply perSite
    intro U u e
    apply one U u
    intro v hv w hw
    exact Fin.ext (by rw [hr v (u hv),hr w (u hw),e v hv w hw])
  exact clusterPrice old sub ht he (base f j) (fun v hv => hr v (sub hv)) dest le_rfl delay short
#print axioms outerPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
