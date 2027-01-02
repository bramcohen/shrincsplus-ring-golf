import Alias29PinFlexClub
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {j i t u : ℕ} {M : ℚ} {U V : Finset X} {f : FrameOf}
def origin (f : FrameOf) (j u : ℕ) (lo : ℤ) :=
  ((size j*f.site.val+(if f.reverse then size j-1-(lo+u-1)-1024 else 1024+lo))%2049).toNat
theorem indexOf {x lo : ℤ} {y : Site} (e : f.atSite j y (1024+x)) (l : lo ≤ x)
    (h : x < lo+u) : ∃ k : Fin u,y.val = (origin f j u lo+k.val)%2049 := by
  let z := if f.reverse then lo+u-1-x else x-lo
  have v : 0 ≤ z ∧ z < u := by unfold z;split <;> omega
  refine ⟨⟨z.toNat,by omega⟩,?_⟩
  change y.val = (origin f j u lo+z.toNat)%2049
  have := y.isLt
  cases c : f.reverse <;>
    simp only [z,origin,FrameOf.atSite,Geometry.same,orient,c,Bool.false_eq_true,↓reduceIte] at e ⊢ <;> omega
theorem Club.interval (h : Club p w U i j M) (sub : V ⊆ U) (lo : ℤ) (pos : 0<u)
    (span : ∀ a ∈ V,∃ x,markAt (p a) w i j x ∧ lo ≤ x ∧ x < lo+u)
    (l : i+1+j ≤ t) (b : t ≤ 44) {y : Site} (dest : ∀ a ∈ V,(p a).site t=y) :
    Sparse p blank V t (M*(ceiling (u*2^(t-(i+1+j))):ℚ)/2^(t-(i+1+j))) := by
  letI : Nonempty (Fin u) := ⟨⟨0,pos⟩⟩
  have each (a) (v : a ∈ V) : ∃ k : Fin u,
      ((p a).site (i+1+j)).val=(origin (frame w i) j u lo+k.val)%2049 := by
    obtain ⟨x,m,r,s⟩ := span a v
    exact indexOf (y:=(p a).site (i+1+j)) m.2.2 r s
  choose! k hk using each
  have old : Sparse p k V (i+1+j) M := by
    apply perSite
    intro T st eq
    apply h.one T (st.trans sub)
    intro a ha b hb
    exact Fin.ext (by rw [hk a (st ha),hk b (st hb),eq a ha b hb])
  exact cluster old (Subset.refl _) l b _ hk dest
#print axioms Club.interval

end

section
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

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable [DecidableEq X] {i j t : ℕ} {M N : ℚ} {A B U V : Finset X} {y : Site}
theorem sumSite (sub : V ⊆ A ∪ B) (ha : Sparse p blank A t M) (hb : Sparse p blank B t N) :
    Sparse p blank V t (M+N) := by
  intro T st eq
  have a := ha (T ∩ A) inter_subset_right
    (fun x hx z hz => eq x (mem_inter.mp hx).1 z (mem_inter.mp hz).1)
  have b := hb (T ∩ B) inter_subset_right
    (fun x hx z hz => eq x (mem_inter.mp hx).1 z (mem_inter.mp hz).1)
  have u : T ⊆ T ∩ A ∪ T ∩ B := by
    intro x hx
    rcases mem_union.mp (sub (st hx)) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
  have k := Nat.cast_le (α:=ℚ) |>.mpr ((card_le_card u).trans (card_union_le _ _))
  rw [Nat.cast_add] at k
  refine (mul_le_mul_of_nonneg_right k (by positivity : (0:ℚ) ≤ 2^(44-t))).trans ?_
  rw [add_mul];exact add_le_add a b
def twoFee (j age : ℕ) := if 12 ≤ age then (2:ℚ)^j/2048 else 3*(2:ℚ)^j/2048
theorem paired (e : Club p w A i (j-1) M) (m : Club p w B i j M)
    (l : 2 ≤ j) (age : i+1+10 ≤ t) (stop : t ≤ 44) (av : V ⊆ A ∪ B)
    (dest : ∀ a ∈ V,(p a).site t=y)
    (u : ∀ a ∈ V ∩ A,∃ x,markAt (p a) w i (j-1) x ∧ 0 ≤ x ∧ x < (0:ℤ)+(edgeSpan j:ℤ))
    (v : ∀ a ∈ V ∩ B,∃ x,markAt (p a) w i j x ∧ 1 ≤ x ∧ x < (1:ℤ)+(innerSpan j:ℤ)) :
    Sparse p blank V t (M*twoFee j (t-(i+1))) := by
  have r := m.width
  have pos : 0 < innerSpan j := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j-1)
    unfold innerSpan;omega
  have a := e.interval inter_subset_right 0 (Nat.succ_pos _ : 0 < edgeSpan j)
    u (by omega) stop (fun x hx => dest x (mem_inter.mp hx).1)
  have b := m.interval inter_subset_right 1 pos v (by omega) stop (fun x hx => dest x (mem_inter.mp hx).1)
  have k : V ⊆ V ∩ A ∪ V ∩ B := by rw [←inter_union_distrib_left];exact subset_inter (Subset.refl _) av
  refine sparseMono p (sumSite k a b) (Subset.refl _) ?_
  rw [show t-(i+1+(j-1))=t-(i+1)-j+1 by omega,
      show t-(i+1+j)=t-(i+1)-j by omega,mul_div_assoc,mul_div_assoc,←mul_add]
  apply mul_le_mul_of_nonneg_left _ e.low
  unfold twoFee
  split
  · exact farFee l r (by omega) (by omega)
  exact nearFee l r (by omega)
#print axioms paired

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
