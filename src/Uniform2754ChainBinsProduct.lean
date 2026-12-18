import Uniform2754ChainBinsDecode
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Paired.ChainHistory Uniform2754.ChainMask Uniform2754.Small.Digits
open Uniform2754.ChainActive (entries role)
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option exponentiation.threshold 50000
variable {J : Type} [Fintype J] [DecidableEq J] {s : J → Kind} {k t l : ℕ}

def NaturalKinds (s : J → Kind) :=
  ∀ j, s j = .center ∨ s j = .free ∨ s j = .fresh ∨ s j = .older

theorem polySet (size : ℕ) (on : Bool) (u b r m : ℕ) (v : Quad) (A : Finset J)
    (hv : ∀ i, v i ≤ Paths.cap b + 1) (hs : NaturalKinds s)
    (ha : ∀ j ∈ A, s j ≠ .center) (hk : population s .center = k) (hl : A.card = l)
    (hJ : Fintype.card J = k + (t+l)) :
    poly size on (fun j y => Uniform2754.ChainActive.entries u b (s j)
      (if j ∈ A then Uniform2754.ChainActive.role r else Uniform2754.ChainActive.role 0) (bits m) y v)
      = product9 size on (nine u b r m v) k t l := by
  have ht : (univ.filter (fun j => s j ≠ .center ∧ j ∉ A)).card = t := by
    have h : population s .center + ((univ.filter (fun j => s j ≠ .center ∧ j ∉ A)).card + A.card) =
        Fintype.card J := by
      rw [←card_univ,show A.card = (univ.filter fun j => j ∈ A).card by simp]
      simp only [population,card_filter,←sum_add_distrib]
      rw [card_eq_sum_ones]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ A
      · simp [hj,ha j hj]
      by_cases hc : s j = .center <;> simp [hc,hj]
    omega
  rw [product9,nineEq _ _ _ _ _ hv]
  dsimp only
  rw [decodeEq _ _ _ _ _ _ _ _ (Or.inl rfl),decodeEq _ _ _ _ _ _ _ _ (Or.inr rfl),
    decodeEq _ _ _ _ _ _ _ _ (Or.inr rfl)]
  let C := fun c q => Uniform2754.Small.Digits.lane size on
    (fun y => Uniform2754.ChainActive.entries u b c (Uniform2754.ChainActive.role q) (bits m) y v)
  have e (j : J) :
      Uniform2754.Small.Digits.lane size on (fun y => Uniform2754.ChainActive.entries u b (s j)
        (if j ∈ A then Uniform2754.ChainActive.role r else Uniform2754.ChainActive.role 0) (bits m) y v) =
      (if s j = .center then C .center 0 else 1) *
      (if s j ≠ .center ∧ j ∉ A then C .free 0 else 1) *
      (if j ∈ A then C .free r else 1) := by
    by_cases hj : j ∈ A
    · have ne := ha j hj
      have he := (hs j).resolve_left ne
      simp only [hj,if_true,ne,if_false,not_true_eq_false,and_false,one_mul,sameEntry _ _ _ _ _ _ he]
      rfl
    by_cases hc : s j = .center
    · simp [hj,hc,C]
    have he := (hs j).resolve_left hc
    simp [hj,hc,sameEntry _ _ _ _ _ _ he,C]
  unfold poly
  simp_rw [e]
  rw [prod_mul_distrib,prod_mul_distrib,←prod_filter,←prod_filter,←prod_filter,
    show (univ.filter fun j => j ∈ A) = A by ext; simp,prod_const,prod_const,prod_const,
    ht,hl,show (univ.filter fun j => s j = .center).card = k from hk]

theorem polyOrd (size : ℕ) (on : Bool) (u b m : ℕ) (v : Quad)
    (hv : ∀ i, v i ≤ Paths.cap b + 1) (hs : NaturalKinds s)
    (hk : population s .center = k) (hJ : Fintype.card J = k + t) :
    poly size on (fun j y => Uniform2754.ChainActive.entries u b (s j)
      (Uniform2754.ChainActive.role 0) (bits m) y v) =
      product9 size on (nine u b 0 m v) k t 0 := by
  simpa only [ite_self] using polySet (t:=t) size on u b 0 m v ∅ hv hs
    (by simp) hk card_empty (by simpa using hJ)

theorem polyRole (size : ℕ) (on : Bool) (u b r m : ℕ) (v : Quad)
    (hv : ∀ i, v i ≤ Paths.cap b + 1) (hs : NaturalKinds s)
    {x : J} (hx : s x ≠ .center)
    (hk : population s .center = k) (hJ : Fintype.card J = k + (t+1)) :
    poly size on (fun j y => Uniform2754.ChainActive.entries u b (s j)
      (if j = x then Uniform2754.ChainActive.role r else Uniform2754.ChainActive.role 0)
       (bits m) y v) =
      product9 size on (nine u b r m v) k t 1 := by
  simpa only [mem_singleton] using polySet (t:=t) size on u b r m v {x} hv hs
    (by simpa using hx) hk (card_singleton x) hJ

theorem bits0 : bits 0 = ∅ := by decide +kernel
theorem bits2 : bits 2 = {1} := by decide +kernel
theorem bits4 : bits 4 = {2} := by decide +kernel
theorem bits6 : bits 6 = {1,2} := by decide +kernel
theorem bits8 : bits 8 = {3} := by decide +kernel
theorem bits10 : bits 10 = {1,3} := by decide +kernel
theorem bits12 : bits 12 = {2,3} := by decide +kernel
theorem bits14 : bits 14 = {1,2,3} := by decide +kernel

#print axioms polyOrd
#print axioms polyRole
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
