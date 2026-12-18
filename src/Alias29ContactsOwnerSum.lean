import Alias29ContactsBind
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {H X : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  {u : ℕ} (p : X → Path) (key : X → Fin u) (w : Path)
  (v : Word44) (U : (H → X) → Terms)
def rootGroup (K : Finset H) (j : H) : Stage := if j ∈ K then .centered else .pending
def rootMass (u : ℕ) (K : Finset H) (j : H) : ℚ :=
  if j ∈ K then 2^44 else ((u-1:ℕ):ℚ)*2^44
def rootSet (K : Finset H) (j : H) :=
  univ.filter (fun x => ((p x).site 0 = w.site 0 ↔ j ∈ K))

def rootView (K : Finset H) : Overlay 0 (rootGroup K) where
  z := ∅
  tag := ∅
  past j := by unfold rootGroup;split <;> trivial
  recent := by simp [group];intro j;unfold rootGroup;split <;> decide
  older := by simp
  paid := by simp [marks,group];intro j;unfold rootGroup;split <;> decide
  member := by simp
  oneX := by
    have z : marks 0 1 (rootGroup K) = ∅ := by
      ext j;simp [marks,group];unfold rootGroup;split <;> decide
    simp [z]
  oneY := by
    have z : marks 0 2 (rootGroup K) = ∅ := by
      ext j;simp [marks,group];unfold rootGroup;split <;> decide
    simp [z]
  oneZ := by simp

def zeroState (k : ℕ) : Count := ⟨k,0,0,0,0,0,0⟩

theorem rootCount (K : Finset H) : (rootView K).count = zeroState K.card := by
  have e : centers (rootGroup K) = K := by
    ext j
    constructor
    · intro h
      have a : (rootGroup K j).live=true := (mem_filter.mp h).2
      by_contra k;rw [rootGroup,if_neg k] at a;contradiction
    intro h
    apply mem_filter.mpr
    exact ⟨mem_univ _,by rw [rootGroup,if_pos h];rfl⟩
  have z (n : ℕ) (h : n=1 ∨ n=2) : group 0 n (rootGroup K) = ∅ := by
    ext j
    simp [group]
    rcases h with rfl|rfl <;> unfold rootGroup <;> split <;> decide
  rw [Overlay.count,e]
  simp [marks,z 1 (by decide),z 2 (by decide),rootView,zeroState]

def Authentic (p : X → Path) (key : X → Fin u) : Prop :=
  (∀ x, ((p x).site 0).val=(key x).val) ∧
  ∀ x y, key x=key y → (∀ i, i<44 → (p x).dir i=(p y).dir i) → x=y

omit [Fintype H] [DecidableEq X] in
theorem rootHistory (hu : Width u) (auth : Authentic p key) (K : Finset H) (j : H) :
    History p key w (rootSet p w K j) 0 (rootMass u K j) (rootGroup K j) := by
  have c (x) (hx : x ∈ rootSet p w K j) := (mem_filter.mp hx).2
  by_cases h : j ∈ K
  · rw [rootGroup,rootMass,if_pos h,if_pos h]
    refine ⟨fun x hx => iff_of_true ((c x hx).mpr h) rfl,?_⟩
    apply injectionSparse
    intro x hx y hy _ d
    apply auth.2 _ _ _ d
    apply Fin.ext
    rw [←auth.1,←auth.1,(c x hx).mpr h,(c y hy).mpr h]
  rw [rootGroup,rootMass,if_neg h,if_neg h]
  have nz : ((u-1:ℕ):ℚ) ≠ 0 := by rcases hu with rfl|rfl|rfl <;> norm_num
  refine ⟨fun x hx => iff_of_false (mt (c x hx).mp h) Bool.false_ne_true,?_,
    fun x hx => ⟨mt (c x hx).mp h,auth.1 x⟩⟩
  rw [mul_div_cancel_left₀ _ nz]
  exact injectionSparse p fun x _ y _ => auth.2 x y

theorem exactRoot (K : Finset H) :
    (∏ j, rootMass u K j) = (2:ℚ)^(44*Fintype.card H) * ((u-1:ℕ):ℚ)^(Fintype.card H-K.card) := by
  have e (j : H) : rootMass u K j =
      (2:ℚ)^44 * (if j ∈ univ \ K then ((u-1:ℕ):ℚ) else 1) := by
    by_cases h : j ∈ K <;> simp [rootMass,h,mul_comm]
  simp_rw [e]
  rw [prod_mul_distrib,prod_const,card_univ,←prod_filter,filter_mem_eq_inter,univ_inter,
    prod_const,card_sdiff_of_subset (subset_univ _),card_univ,pow_mul]

def ownerNumerator (u q : ℕ) (F : Next) :=
  ∑ k ∈ range (q+1), (q.choose k:ℚ) * (((u-1:ℕ):ℚ)^(q-k) * F (zeroState k) 16)

theorem ownerSum (hu : Width u) (auth : Authentic p key) {F : Next}
    (h : Good p key v U 0 F) :
    (∑ a, value p v U a 0 16) ≤ (2:ℚ)^(44*Fintype.card H) * ownerNumerator u (Fintype.card H) F := by
  let A := fun K : Finset H => Fintype.piFinset (rootSet p (fromRoute v) K)
  have cover : ∀ a ∈ univ, ∃ K, a ∈ A K := by
    intro a _
    refine ⟨univ.filter (fun j => (p (a j)).site 0=(fromRoute v).site 0),?_⟩
    simp [A,rootSet,Fintype.mem_piFinset]
  refine (splitSum _ _ cover (fun a => value p v U a 0 16)
    (fun a => balancePos _ _ (U a).hm (U a).hd (U a).hx _ _)).trans ?_
  let f (k : ℕ) := ((u-1:ℕ):ℚ)^(Fintype.card H-k) * F (zeroState k) 16
  have z : ownerNumerator u (Fintype.card H) F = ∑ K : Finset H, f K.card := by
    rw [← powerset_univ,sum_powerset_apply_card]
    simp [ownerNumerator,f,nsmul_eq_mul]
  rw [z,mul_sum]
  apply sum_le_sum
  intro K _
  have e := h (rootView K) _ _ (rootHistory p key _ hu auth K) 16 (by decide)
  rw [exactRoot,rootCount,mul_assoc] at e
  exact e
#print axioms ownerSum
end
end Short2755.Primary.RootGame.Alias29.Reentry
