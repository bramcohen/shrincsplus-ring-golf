import Uniform2752InteriorJointWindow
import Uniform2752InteriorBandPhysicalDate

/-! JointSievePrice2752. Actual rates before count compression. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Boundary Uniform2752InteriorBandFirstTerms Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def tariff (q : ℕ) (m : ℕ → Menu) (b f : ℕ) := sieveTable q b (m f)

def sieveRate (q : ℕ) (m : Menu) (n d : ℕ) : ℚ :=
  let r := m.front.rate n m.cap
  let v := (wmix (upperRef q r m.first m.triple m.K)).getD []
  (v.getD d 0 : ℕ) / (2^231 : ℚ)

theorem sieveNonneg (q : ℕ) (m : Menu) (n d : ℕ) : 0 ≤ sieveRate q m n d := by
  unfold sieveRate
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem sieveCap (q b n : ℕ) (m : ℕ → Menu) (f d : ℕ) (hn : n ≤ before b) :
    sieveRate q (m f) n d ≤ quote (tariff q m b) f (index b n) d := by
  obtain ⟨v,u,hv,hu,le⟩ := first_lookup (sieveTable_eq q b (m f)) hn
  have lo : (m f).front.rate (before b) (m f).cap ≤ (m f).front.rate n (m f).cap := by
    unfold Front.rate
    omega
  have hi : (m f).front.rate n (m f).cap ≤ (m f).front.rate 0 (m f).cap := by
    unfold Front.rate
    omega
  unfold mixAt menuRows at hv
  rw [keysLookup _ _ _ _ _ lo hi] at hv
  change wmix (upperRef q ((m f).front.rate n (m f).cap) (m f).first (m f).triple (m f).K) = some v at hv
  unfold sieveRate quote tariff index
  simp only [hv,List.getD_eq_getElem?_getD,hu,Option.getD_some]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (by simpa only [List.getD_eq_getElem?_getD] using le d)

theorem filledLabels (q : ℕ) (c : Case) (a : Data) (m : ℕ → Menu) (b : ℕ) :
    ((matrixBlock c (fill q c a m) b).flags.map FlagIn.f) = (a.flags b).map Flag.f := by
  simp [matrixBlock,Uniform2752InteriorBandMatrix.toBlock,block,fill,List.map_map,
    Function.comp_def,flagSrc]

theorem sieveFirst {X : Type} [Fintype X] (k : Fin 3) (q : ℕ) (c : Case)
    (a : Data) (m : ℕ → Menu) (b n : ℕ) (eq : b = c.2.2/4) (hb : b < 11)
    (phys : PhysicalRow) (g : Program X) (addr : ℕ → X → Address) (s : X)
    (fi : FlagIn) (w : Change → X → ℚ)
    (atS : addr b s = ⟨0,fi.f,n⟩) (hn : n ≤ before b)
    (nd : ((a.flags b).map Flag.f).Nodup)
    (hf : fi ∈ (matrixBlock c (fill q c a m) b).flags)
    (steps : let p := inputs k q c (fill q c a m)
             ∀ d op W, ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi d op W →
               Nonempty (PhysicalStep phys p addr b n fi op W
                 (w (d,qadvance op W fi.f)) (g.mark b s)))
    (up : ∀ x, g.w b s x ≤ scale b n *
      mixture (alternatives (inputs k q c (fill q c a m)) b fi) (sieveRate q (m fi.f) n) w x) :
    PhysicalDate phys (quote (tariff q m b)) (inputs k q c (fill q c a m)) g addr b s := by
  have atB := atBlock k q c (fill q c a m) (10-b) (by omega)
  rw [show 10-(10-b) = b by omega] at atB
  refine PhysicalDate.first (rate := sieveRate q (m fi.f) n) (w := w) atS atB
    ?_ hf ?_ ?_ (fun d _ => sieveNonneg _ _ _ _) (fun d => sieveCap q b n m fi.f d hn)
    steps up
  · rw [filledLabels]
    exact nd
  · change decide (b = c.2.2/4) = true
    exact decide_eq_true eq
  · unfold before at hn
    split_ifs at hn <;> omega

#print axioms sieveCap
#print axioms sieveFirst
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
