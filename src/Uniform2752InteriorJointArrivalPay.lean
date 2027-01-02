import Uniform2752InteriorJointNetPrice

/-! JointArrivalPay2752. -/
namespace Uniform2752InteriorBandCore.Exact
open Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
set_option autoImplicit false
set_option maxHeartbeats 900000
private theorem maxSite (s : List Nat) (a : Nat) :
    a ≤ s.foldl max a ∧ ∀ x ∈ s, x ≤ s.foldl max a := by
  induction s generalizing a with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons]
    obtain ⟨h,g⟩ := ih (max a y)
    refine ⟨by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | he
    · omega
    · exact g _ he

private theorem indexed (s : List Nat) :
    s.zipIdx = List.ofFn (fun j : Fin s.length => (s.get j, j.val)) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getElem_zipIdx]

def charge (K : Consts) (L : ℕ → ℕ → ℚ) (row : List Weight) :=
  (row.map fun x => L x.1 x.2.1 * ((x.2.2 : ℚ) / K.den)).sum

def siteRate (K : Consts) (s : List ℕ) (j : Fin s.length) : ℚ := (s.get j : ℚ) / K.u

private theorem rateCap (K : Consts) (s : List ℕ) (j : Fin s.length) :
    siteRate K s j ≤ (s.foldl max 0 : ℕ) / (K.u : ℚ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (maxSite s 0).2 _ (List.get_mem s j)

private theorem unfilter (K : Consts) (L : ℕ → ℕ → ℚ) (P c i : ℕ)
    (l : List (ℕ × ℕ)) :
    let cost := fun x : ℕ × ℕ =>
      L (x.2+1) i * ((extraPrice K P c i x.1 : ℚ) / K.den)
    ((l.filter fun x => c*K.u < x.1).map cost).sum = (l.map cost).sum := by
  intro cost
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : c*K.u < x.1
    · simp [h,ih]
    · have z : cost x = 0 := by
        simp [cost,extraPrice,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]
      simp [h,z,ih]

theorem freeCharge (K : Consts) (s : List ℕ) (c i : ℕ) (L : ℕ → ℕ → ℚ) :
    charge K L (freeRow K s c i) =
      ∑ j : Fin s.length, L (j.val+1) i *
        ((extraPrice K (s.foldl max 0) c i (s.get j) : ℚ) / K.den) := by
  simp only [charge,freeRow,List.map_map]
  let cost := fun x : ℕ × ℕ =>
    L (x.2+1) i * ((extraPrice K (s.foldl max 0) c i x.1 : ℚ) / K.den)
  change ((s.zipIdx.filter fun x => c*K.u < x.1).map cost).sum = _
  refine (unfilter K L (s.foldl max 0) c i s.zipIdx).trans ?_
  change (s.zipIdx.map cost).sum = _
  rw [indexed, List.map_ofFn, List.sum_ofFn] <;> rfl

theorem emptyCharge (K : Consts) (ok : Scale K) (L : ℕ → ℕ → ℚ) :
    charge K L [(0,0,K.den)] = L 0 0 := by
  have hd : (0 : ℚ) < K.den := by exact_mod_cast ok.pos
  simp [charge,hd.ne']

theorem freePay (K : Consts) (s : List ℕ) (c i : ℕ) (ok : Scale K) (hi : i < K.arrivals)
    (L : ℕ → ℕ → ℚ)
    (order : (Fin (i+1) → Fin s.length) → Equiv.Perm (Fin (i+1)))
    (w : (Fin (i+1) → Fin s.length) → ℚ) (nn : ∀ x, 0 ≤ w x)
    (lookup : ∀ j : Fin s.length, L (j.val+1) i = Arrival.forced K.b w j) :
    (∑ x, w x * Arrival.bill (siteRate K s) c x (order x)) / Arrival.divisor K.b (i+1) ≤
      charge K L (freeRow K s c i) := by
  have hb : (0 : ℚ) < K.b := by exact_mod_cast ok.b
  rw [freeCharge]
  refine (Arrival.law_bound _ _ c (rateCap K s) hb order w nn).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [lookup j,extraNet K _ c i _ ok hi]
  unfold siteRate
  ring

theorem forcedPay (K : Consts) (s : List ℕ) (c force i : ℕ) (ok : Scale K)
    (hi : i < K.arrivals) (L : ℕ → ℕ → ℚ)
    (order : (Fin i → Fin s.length) → Equiv.Perm (Fin i))
    (w : (Fin i → Fin s.length) → ℚ) (nn : ∀ x, 0 ≤ w x)
    (lookup : L force i = (∑ x, w x) / Arrival.divisor K.b i) :
    (∑ x, w x * ∏ j, Arrival.net (siteRate K s (x (order x j))) c j.val) /
      Arrival.divisor K.b i ≤ charge K L (forcedRow K s c force i) := by
  have hb : (0 : ℚ) < K.b := by exact_mod_cast ok.b
  refine (Arrival.compulsory _ _ c (rateCap K s) hb order w nn).trans_eq ?_
  simp only [charge,forcedRow,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  change _ = L force i * ((compulsoryPrice K (s.foldl max 0) c i : ℚ) / K.den) + 0
  rw [add_zero,lookup,compulsoryNet K _ c i ok hi]

#print axioms freeCharge
#print axioms emptyCharge
#print axioms freePay
#print axioms forcedPay
end Uniform2752InteriorBandCore.Exact
