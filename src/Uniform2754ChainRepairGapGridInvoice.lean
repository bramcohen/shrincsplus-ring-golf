import Uniform2754ChainRepairGapPoolGrid

/-! A certificate for a batch of starts may use larger tile prices than any one
start. Decode the two side vectors at scale 2^448 and their base at scale 2^80. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
open Finset Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem Admits.lower {D : Band Tile} {U : Finset Tile} {g stop : ℤ}
    {p q : Tile → ℚ} {V : ℤ → ℤ → ℚ} (h : Admits D U g stop q V)
    (hg : 0 ≤ g) (pos : ∀ t ∈ U, 0 ≤ p t) (le : ∀ t, D.allowed t → p t ≤ q t) :
    Admits D U g stop p V := by
  refine ⟨h.contains,h.ends,pos,h.nonneg,h.last,?_⟩
  intro l r hl hu hr he
  refine le_trans (sum_le_sum ?_) (h.step l r hl hu hr he)
  intro t ht
  have hit := (mem_filter.mp ht).2.1
  exact mul_le_mul_of_nonneg_right (le t hit.1)
    (h.nonneg _ _ (by omega) (by omega) (hr.trans hit.2.2.le) (h.ends _ hit.1))

def SidePrice (D : Band Tile) (g stop : ℤ) (p : Tile → ℚ) (v : ℕ) :=
  ∃ (U : Finset Tile) (q : Tile → ℚ) (V : ℤ → ℤ → ℚ),
    Admits D U g stop q V ∧ (∀ t ∈ U, 0 ≤ p t) ∧ (∀ t, D.allowed t → p t ≤ q t) ∧
      V (-1) 0 ≤ (v : ℚ)/2^448

theorem SidePrice.decode {D : Band Tile} {g stop : ℤ} {p : Tile → ℚ} {v : ℕ}
    (h : SidePrice D g stop p v) (hg : 0 ≤ g) (hs : 0 ≤ stop) :
    ∃ U V, Admits D U g stop p V ∧ 0 ≤ V (-1) 0 ∧ V (-1) 0 ≤ (v : ℚ)/2^448 := by
  obtain ⟨U,q,V,w,pos,le,b⟩ := h
  exact ⟨U,V,w.lower hg pos le,w.nonneg _ _ le_rfl (by omega) le_rfl hs,b⟩

def endpointTotal (i : Fin 63) (L R : ℕ → ℕ) :=
  let N := 2048-(i.val+1)
  ∑ y ∈ range (N+1), L y * R (N-y)

theorem endpointTotal_eq (i : Fin 63) (L R : ℕ → ℕ) :
    (∑ y ∈ starts i, L y.toNat * R (2048-y-(i.val+1 : ℤ)).toNat) = endpointTotal i L R := by
  unfold starts endpointTotal
  apply sum_bij (fun y _ => y.toNat)
  · intro y hy
    rw [mem_Icc] at hy
    rw [mem_range]
    omega
  · intro y hy z hz e
    rw [mem_Icc] at hy hz
    omega
  · intro y hy
    rw [mem_range] at hy
    exact ⟨y,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro y hy
    rw [mem_Icc] at hy
    rw [show (2048-y-(i.val+1 : ℤ)).toNat = 2048-(i.val+1)-y.toNat by omega]

theorem gridOfSides {i : Fin 63} {e g : ℤ} {a : ℕ} {D o x : ℚ} {V : ℕ → ℚ}
    (B : ℕ) (L R : ℕ → ℕ)
    (base : 0 ≤ gridBase g a D o x V ∧ gridBase g a D o x V ≤ (B : ℚ)/2^80)
    (sides : ∀ y ∈ starts i,
      SidePrice (front y) i.val y (gridFee e g a D o x V y) (L y.toNat) ∧
      SidePrice (back y (i.val+1)) (i.val+1) (2048-y-(i.val+1)) (gridFee e g a D o x V y)
        (R (2048-y-(i.val+1 : ℤ)).toNat)) :
    Grid i e g a D o x V ((B : ℚ) * endpointTotal i L R / 2^976) := by
  refine ⟨base.1,fun y => (B : ℚ) * ((L y.toNat * R (2048-y-(i.val+1 : ℤ)).toNat : ℕ) : ℚ) /
    2^976,?_,?_⟩
  · rw [← sum_div,← mul_sum,← Nat.cast_sum,endpointTotal_eq]
  intro y hy
  obtain ⟨l,r⟩ := sides y hy
  have bounds := mem_Icc.mp hy
  obtain ⟨S,A,sa,na,pa⟩ := l.decode (by omega) bounds.1
  obtain ⟨T,B',tb,nb,pb⟩ := r.decode (by omega) (by omega)
  refine ⟨S,T,A,B',sa,tb,?_⟩
  refine le_trans (mul_le_mul (mul_le_mul base.2 pa na (by positivity)) pb nb (by positivity))
    (le_of_eq ?_)
  dsimp only
  rw [Nat.cast_mul,div_mul_div_comm,div_mul_div_comm,← pow_add,← pow_add,mul_assoc]

#print axioms Admits.lower
#print axioms endpointTotal_eq
#print axioms gridOfSides
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
