import Alias29PinFlexClub
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

def clusterFee (n d : ℕ) := (ceiling (n*2^d):ℚ)/2^d
def edgeSpan (j : ℕ) := 2^(j-2)+1
def innerSpan (j : ℕ) := 2^(j-1)-1
set_option maxHeartbeats 14000000
theorem farTest : ∀ j : Fin 7,∀ h : Fin 33,
    let a := j.val+2
    let d := h.val+12-a
    (ceiling (edgeSpan a*2^(d+1))+2*ceiling (innerSpan a*2^d))*2048 ≤ 2^a*2^(d+1) := by
  decide +kernel
theorem farFee {j h : ℕ} (l : 2 ≤ j) (r : j ≤ 8) (b : 12 ≤ h) (u : h ≤ 44) :
    clusterFee (edgeSpan j) (h-j+1) + clusterFee (innerSpan j) (h-j) ≤ (2:ℚ)^j/2048 := by
  have e := farTest ⟨j-2,by omega⟩ ⟨h-12,by omega⟩
  dsimp only at e
  rw [Nat.sub_add_cancel l,Nat.sub_add_cancel b] at e
  let d := h-j
  let f := (ceiling (edgeSpan j*2^(d+1)):ℚ)
  let g := (ceiling (innerSpan j*2^d):ℚ)
  have eq : f/(2:ℚ)^(d+1)+g/2^d = (f+2*g)/2^(d+1) := by
    rw [pow_succ];field_simp
  change f/2^(d+1)+g/2^d ≤ _
  rw [eq,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold f g d
  exact_mod_cast e
theorem nearFee {j h : ℕ} (l : 2 ≤ j) (r : j ≤ 8) (b : 10 ≤ h) :
    clusterFee (edgeSpan j) (h-j+1) + clusterFee (innerSpan j) (h-j) ≤ 3*(2:ℚ)^j/2048 := by
  have a : edgeSpan j ≤ 2^(j-1) := by
    unfold edgeSpan
    rw [show j-1=j-2+1 by omega,pow_succ]
    have : 0 < (2:ℕ)^(j-2) := by positivity
    omega
  have d : innerSpan j ≤ 2^j := (Nat.sub_le ..).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  refine (add_le_add (groupRatio a (by omega : 10 ≤ j-1+(h-j+1)) (by decide))
    (groupRatio d (by omega : 10 ≤ j+(h-j)) (by decide))).trans ?_
  have e : (2:ℚ)^j=2^(j-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [e];exact le_of_eq (by ring)
#print axioms farFee
#print axioms nearFee

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
