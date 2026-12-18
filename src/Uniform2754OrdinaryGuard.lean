import Alias29CoverComplete
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Finset Contacts Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

/-- A fresh d-bit affine suffix, in units of 1/2048. -/
def units (t j : ℕ) : ℕ := 2^(11-(44-t-j))

theorem guardPoint (t j x y : ℕ) :
    ((univ.filter fun u : Fin (2^(44-t-j)) => (x+u.val)%2049 = y).card : ℚ) / 2^(44-t-j) ≤
      (units t j : ℚ) / 2048 := by
  let d := 44-t-j
  have sizeBound : 2^d ≤ 2048 * 2^(d-11) := by
    rw [show 2048 = (2:ℕ)^11 by decide, ←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have count : (univ.filter fun u : Fin (2^d) => (x+u.val)%2049 = y).card ≤ 2^(d-11) := by
    refine le_trans (b:=(range (2^(d-11))).card) ?_ (card_range _).le
    apply card_le_card_of_injOn (fun u => u.val/2048)
    · intro i _
      exact mem_range.mpr (by dsimp;omega)
    · intro i hi l hl eq
      have z := (mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm
      change i.val/2048=l.val/2048 at eq
      apply Fin.ext
      omega
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  unfold units
  change (↑(2^(d-11) : ℕ):ℚ)*2048 ≤ ↑(2^(11-d) : ℕ)*2^d
  norm_cast
  rw [show 2048 = (2:ℕ)^11 by decide, ←pow_add, ←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {H : Type} {f : FrameOf} {p : Tapes H} {t : ℕ}
    {a b c d : Mark H}

theorem takeStep {v : Mark H} {vs : List (Mark H)} {l r : ℤ}
    (h : (profile f p t 11).Trail 0 (size 11) l r (v::vs)) :
    Cover.L 11 v.i v.x ≤ r ∧
      (profile f p t 11).Trail 0 (size 11) (r+0) (R 11 v.i v.x) vs := by
  cases h with
  | take u _ e => exact ⟨by simpa [profile] using u.2.1,e⟩

/-- At least one of the first three markers is early, or the rightmost
    marker is at generation zero. This accounts for doubling on the right. -/
theorem early (h : Complete f p t 11 [a,b,c,d]) :
    a.i ≤ 1 ∨ b.i ≤ 1 ∨ c.i ≤ 1 ∨ d.i = 0 := by
  have hl (x : Mark H) (hx : x ∈ [a,b,c,d]) : x.i ≤ 2 := by
    have h' := levels h le_rfl x hx
    simp only [List.length_cons,List.length_nil] at h'
    omega
  have ha := hl a (by simp)
  have hb := hl b (by simp)
  have hc := hl c (by simp)
  have hd := hl d (by simp)
  by_contra! z
  have eq1 : a.i=2 := by omega
  have eq2 : b.i=2 := by omega
  have eq3 : c.i=2 := by omega
  obtain ⟨u,h⟩ := takeStep h
  obtain ⟨v,h⟩ := takeStep h
  obtain ⟨w,h⟩ := takeStep h
  obtain ⟨r,h⟩ := takeStep h
  have he : R 11 d.i d.x = size 11 := by
    generalize e : R 11 d.i d.x = v at h
    cases h
    rfl
  rcases show d.i=1 ∨ d.i=2 by omega with e|e <;>
    simp only [eq1,eq2,eq3,e,Cover.L,R,show 11-2-1=8 by decide,
      show 11-1-1=9 by decide,show size 8=256 by decide,show size 9=512 by decide,
      show size 11=2048 by decide] at u v w r he <;> omega

/-- For three markers, 32, 33 and 34 give (2,1,1), (4,2,2) and (8,4,4). -/
theorem triple (h : Complete f p t 11 [a,b,c]) (lo : 32 ≤ t) (hi : t ≤ 34) :
    units t a.i ≤ 2^(t-32) ∧ units t b.i ≤ 2^(t-32) ∧
    2 * units t c.i ≤ 2 * 2^(t-32) := by
  have bound (x : Mark H) (hx : x ∈ [a,b,c]) : units t x.i ≤ 2^(t-32) := by
    have l := levels h le_rfl x hx
    simp only [List.length_cons,List.length_nil] at l
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨bound a (by simp),bound b (by simp),Nat.mul_le_mul_left 2 (bound c (by simp))⟩

/-- At 32 the doubled point rate is at most 4. At 33 and 34 the four
    sorted rates are bounded by (8,4,4,2) and (16,8,8,4) respectively. -/
theorem quad (h : Complete f p t 11 [a,b,c,d]) (lo : 32 ≤ t) (hi : t ≤ 34) :
    let B := 2^(t-31)
    units t a.i ≤ B ∧ units t b.i ≤ B ∧ units t c.i ≤ B ∧
    2 * units t d.i ≤ 2 * B ∧
    (33 ≤ t → units t a.i ≤ 2^(t-32) ∨ units t b.i ≤ 2^(t-32) ∨
      units t c.i ≤ 2^(t-32) ∨ 2 * units t d.i ≤ 2^(t-32)) := by
  have bound (x : Mark H) (hx : x ∈ [a,b,c,d]) : units t x.i ≤ 2^(t-31) := by
    have l := levels h le_rfl x hx
    simp only [List.length_cons,List.length_nil] at l
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨bound a (by simp),bound b (by simp),bound c (by simp),
    Nat.mul_le_mul_left 2 (bound d (by simp)),?_⟩
  intro l
  rcases early h with e|e|e|e
  · exact Or.inl (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Or.inr (Or.inl (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact Or.inr (Or.inr (Or.inl (Nat.pow_le_pow_right (by decide) (by omega))))
  · right; right; right
    rw [units,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms guardPoint
#print axioms triple
#print axioms quad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
