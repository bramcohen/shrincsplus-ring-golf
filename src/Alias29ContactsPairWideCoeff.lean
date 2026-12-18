import Alias29ContactsPairSymmetric
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

def wideTerm (n e l : ℕ) :=
  if e+l≤n then wideCount n (e+l)*(e+l).choose e else 0

theorem wideUnpack (q n : ℕ) (h : n≤q) (d e : ℕ) (v : d≤n) (r : e≤d) :
    unpack (wideBase n) (wideCode q n) (slotIndex q d e) = wideCount n d * d.choose e := by
  let f := fun a : ℕ => wideTerm n (a%(q+1)) (a/(q+1))
  let R := wideBase n
  have z : wideCode q n = _root_.Alias29.Radix.encode R ((q+1)^2) f := by
    let t := fun j l => wideTerm n j l * R^(j+(q+1)*l)
    have y : _root_.Alias29.Radix.encode R ((q+1)^2) f =
        ∑ a ∈ range ((q+1)^2), t (a%(q+1)) (a/(q+1)) := by
      simp only [_root_.Alias29.Radix.encode,f,t,Nat.mod_add_div]
    rw [wideCode,wideExpanded,y,collectSlots q n h t]
    · apply sum_congr rfl
      intro k a
      apply sum_congr rfl
      intro j b
      have w : j+(k-j)=k := by simp only [mem_range] at b;omega
      simp only [t,wideTerm,w,if_pos (Nat.le_of_lt_succ (mem_range.mp a)),pow_add,pow_mul,R]
    intro j l p
    simp [t,wideTerm,if_neg (not_le.mpr p)]
  have m (a : ℕ) (_ : a<(q+1)^2) : f a<R := by
    unfold f wideTerm
    split
    · exact wideBound _ _ _ (by assumption) (Nat.le_add_right _ _)
    exact Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_add_right _ _)
  obtain ⟨a,b,c⟩ := slotBounds q d e r (v.trans h)
  rw [z,extract _ (show 0<R by unfold R wideBase;omega) _ _ m _ a]
  simp only [f,wideTerm,b,c,show e+(d-e)=d by omega,if_pos v]

theorem wideSimple (n d : ℕ) (h : d≤n) :
    unpack (wideBase n) (wideBlock n (wideBase n) 0) d = wideCount n d := by
  have t : wideBlock n (wideBase n) 0 = _root_.Alias29.Radix.encode (wideBase n) (n+1) (wideCount n) := by
    rw [widePolynomial,_root_.Alias29.Radix.encode,add_zero]
  have a (j : ℕ) (l : j<n+1) : wideCount n j < wideBase n := by
    simpa using wideBound n j 0 (Nat.le_of_lt_succ l) (Nat.zero_le _)
  rw [t,extract _ (by unfold wideBase;omega) _ _ a _ (Nat.lt_succ_of_le h)]
#print axioms wideUnpack
#print axioms wideSimple
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
