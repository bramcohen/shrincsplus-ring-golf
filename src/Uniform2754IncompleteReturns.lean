import Uniform2754IncompleteBlockFold
import Alias29PinFlexPaired
import Alias29PinQuiet

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.IncompleteReturns
open Contacts Cover Finset Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

variable {a w : Path} {i j t s k : ℕ} {x z : ℤ}

/-- A later first position from another word. At 44 the guard may use any site.
A silent seam of the next word is also an alias. -/
def Later (a w : Path) (i t : ℕ) : Prop :=
  t = 44 ∨ (i+1 < t ∧ AliasSite (a.site t) (w.site t)) ∨
  ∃ s k z, i < s ∧ t = s+1+k ∧ markAt a w s k z ∧ z < size k

theorem seam (m : markAt a w s 0 1) : AliasSite (a.site (s+1)) (w.site (s+1)) := by
  have e := m.2.2
  change (frame w s).atSite 0 (a.site (s+1)) (1024+1) at e
  have o := Partial.origin w s
  cases b : (frame w s).reverse <;>
    simp only [FrameOf.atSite,orient,b,size,pow_zero,one_mul,AliasSite,Geometry.same,
      Bool.false_eq_true,↓reduceIte] at o e ⊢ <;> omega

theorem chronological (m : markAt a w i j x) (small : j ≤ 8)
    (edge : x < size j ∨ j = 0) (before : i+1+j < 44)
    (hit : Later a w i t) :
    i+1+j < t ∧ (t = 44 ∨ (i+1+9 ≤ t ∧ (t = i+1+9 → x = 0))) := by
  rcases hit with rfl|⟨lt,h⟩|⟨s,k,z,lt,rfl,v,b⟩
  · exact ⟨before,.inl rfl⟩
  · rw [show t = i+1+(t-(i+1)) by omega] at h
    have := returnAlias m small h
    omega
  rw [show s = i+1+(s-(i+1)) by omega] at v
  obtain ⟨y,l,u,r⟩ := nestedCone v b
  have c := coexist (a:=a) (i:=i+1) m.2.2 r
  have := laterMarker small m.1 m.2.1 l u c
  omega

/-- Before relative date ten a strict marker cannot consume any ordinary
owner from this word, or any earlier slot's strict marker. -/
theorem sameWord (m : markAt a w (s+i) j x) (small : i+j ≤ 8) (lt : x < size j)
    (slot : i < 4) :
    Models a w s .dark ∧ ∀ k < i, ¬outerAt a w s k := by
  have u : outerAt a w s i := ⟨j,by omega,small,x,lt,m⟩
  exact ⟨outside u slot,fun _ l v => separate v u l⟩

variable {X : Type} {p : X → Path} {V : Finset X} {M : ℚ} {y : Site}

/-- Per-position control suffices even for inner intervals, which extend
past the outer half. The stop used here is the actual marker date. -/
def Slice (p : X → Path) (w : Path) (V : Finset X) (i j : ℕ) (lo : ℤ) (M : ℚ) :=
  (∀ v ∈ V, ∃ x, markAt (p v) w i j x ∧ x < size j ∧ lo ≤ x ∧ x < lo + (2:ℕ)^j) ∧
  ∀ U ⊆ V, (∀ v ∈ U, ∀ a ∈ U, (p v).site (i+1+j)=(p a).site (i+1+j)) →
    Sparse p blank U (i+1+j) M

theorem sliceFee (h : Slice p w V i j z M)
    (dest : ∀ a ∈ V, (p a).site t = y) (stop : t ≤ 44)
    (start : i+1+j ≤ t) (delay : k ≤ t-(i+1)) (short : k ≤ 11) :
    Sparse p blank V t (M*(2^j/(2:ℚ)^k)) := by
  have each (a) (v : a ∈ V) : ∃ l : Fin (2^j),
      ((p a).site (i+1+j)).val=(Flex.origin (frame w i) j (2^j) z+l.val)%2049 := by
    obtain ⟨x,m,_,r,s⟩ := h.1 a v
    exact Flex.indexOf (y:=(p a).site (i+1+j)) m.2.2 r (by simpa using s)
  choose! key hk using each
  have old : Sparse p key V (i+1+j) M := by
    apply perSite
    intro T st eq
    apply h.2 T st
    intro a ha b hb
    exact Fin.ext (by rw [hk a (st ha),hk b (st hb),eq a ha b hb])
  exact clusterPrice old (Subset.refl _) start stop _ hk dest le_rfl (by omega) short

/-- The guard at date 44 retains its interior even at age nine. The
ordinary age-nine exception is priced from the earlier edge only. -/
theorem grouped [DecidableEq X] {A B : Finset X} {lo : ℤ}
    (e : Slice p w A i (j-1) lo M) (m : Slice p w B i j 1 M)
    (cover : V ⊆ A ∪ B) (sub : A ∪ B ⊆ V)
    (hit : ∀ a ∈ V, Later (p a) w i t)
    (dest : ∀ a ∈ V, (p a).site t = y) (stop : t ≤ 44)
    (l : 2 ≤ j) (u : j ≤ 8) (early : i+1+j < 44)
    (cut : i+1 ≤ 36) (time : k = 10 - (i+1-34)) :
    Sparse p blank V t (M*(3*2^(j+(i+1-34):ℕ)/(2048:ℚ))) := by
  have nn := sparseNonneg p (e.2 ∅ (empty_subset _) (by simp))
  have a : A ⊆ V := subset_union_left.trans sub
  have b : B ⊆ V := subset_union_right.trans sub
  have de := fun v h => dest v (a h)
  have dm := fun v h => dest v (b h)
  have bound : 8 ≤ k ∧ k ≤ 10 := by omega
  have factor : 3*(2:ℚ)^(j+(i+1-34))/2048 =
      2^(j-1)/(2:ℚ)^k + 2^j/(2:ℚ)^k := by
    have q : (2:ℚ)^j = 2^(j-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    rw [pow_add,q,←add_div,div_eq_div_iff (by norm_num) (by positivity)]
    have z : (2:ℚ)^(i+1-34)*2^k = 1024 := by
      rw [←pow_add,show i+1-34+k=10 by omega];norm_num
    linear_combination 6 * (2:ℚ)^(j-1) * z
  rw [factor]
  by_cases d : i+1+k ≤ t
  · rw [mul_add]
    apply Flex.sumSite cover
    · exact sliceFee e de stop (by omega) (by omega) (by omega)
    exact sliceFee m dm stop (by omega) (by omega) (by omega)
  have mid : B = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨x,r,strict,low,_⟩ := m.1 v hv
    have := chronological r u (.inl strict) early (hit v (b hv))
    omega
  rw [mid,union_empty] at cover
  rcases A.eq_empty_or_nonempty with h|⟨v,hv⟩
  · rw [h] at cover
    intro T st _
    rw [show T = ∅ from Subset.antisymm (st.trans cover) (empty_subset _),card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨x,r,strict,_,_⟩ := e.1 v hv
  have age := chronological r (by omega) (.inl strict) (by omega) (hit v (a hv))
  refine sparseMono p (sliceFee (k:=k-1) e de stop (by omega) (by omega) (by omega)) cover ?_
  apply mul_le_mul_of_nonneg_left _ nn
  rw [show (2:ℚ)^k = 2^(k-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)],
    show (2:ℚ)^j = 2^(j-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp
  norm_num

#print axioms grouped
#print axioms chronological
#print axioms sameWord
#print axioms sliceFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.IncompleteReturns

namespace Uniform2754.IncompleteBlockFold
open Finset BlockFold
noncomputable section

def ShortTail (T : Vec Cut ℚ≥0) := ∀ s, s.c ≠ 0 ∨ s.d ≠ 0 → T s = 0

theorem shortSeed (virt : ℕ → ℕ → ℚ≥0) : ShortTail (seed virt) := by
  intro s h
  unfold seed
  split <;> first | rfl | omega

variable (B : Block) (g : Group) {T : Vec Cut ℚ≥0}

/-- Exactly one summand survives. All reused slots are removed from u,
leaving the preceding window x untouched. Neither older class is charged. -/
theorem shortContract (h : ShortTail T) (i L x y z : ℕ) :
    contract B g T i L x y z =
      if g.lo ≤ y + z + L ∧ y + z + L ≤ g.hi ∧ i+x+y+z+L ≤ B.cap then
        if z = 0 then T ⟨i,x,y+L,0,0⟩ * ((L.factorial * (y+L).choose L : ℕ) : ℚ≥0) else 0
      else 0 := by
  unfold contract
  split
  · rw [sum_eq_single_of_mem L (mem_range.mpr (by omega))]
    · split
      · subst z
        simp [phi]
      apply sum_eq_zero
      intro c _
      rw [h _ (by dsimp;omega),zero_mul]
    intro j hj ne
    apply sum_eq_zero
    intro c _
    rw [h _ (by dsimp; have := mem_range.mp hj;omega),zero_mul]
  rfl

theorem shortReturns (h : ShortTail T) (a l i x y z : ℕ) (nz : z ≠ 0) :
    returns B g T a l i x y z = 0 := by
  unfold returns
  apply sum_eq_zero
  intro r _
  simp only [shortContract B g h,if_neg nz,ite_self,zero_mul]

theorem shortKernel (merge : B.merge = true) (h : ShortTail T) :
    ShortTail (kernel B T) := by
  intro s bad
  unfold kernel
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hv
  unfold groupValue
  refine sum_eq_zero fun a _ => sum_eq_zero fun good _ => sum_eq_zero fun m _ => ?_
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
  split
  · rename_i cond
    have nz : z ≠ 0 := by
      rw [←cond.2.2.2.2] at bad
      simpa [target,merge] using bad
    simp [shortReturns B g h _ _ _ _ _ z nz]
  rfl

#print axioms shortContract
#print axioms shortKernel
end
end Uniform2754.IncompleteBlockFold
