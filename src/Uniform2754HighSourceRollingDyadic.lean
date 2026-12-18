import Uniform2754HighSourceRollingScore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
noncomputable section
set_option maxHeartbeats 1600000

def covered : ℕ → List ℕ → List ℕ → Bool
  | _,[],_ => true
  | _,_::_,[] => false
  | j,x::xs,y::ys => decide (x*256^j ≤ y*j.factorial) && covered (j+1) xs ys

theorem covers {x y : List ℕ} {j : ℕ} (a : covered j x y=true) (i : ℕ) :
    get x i*256^(j+i) ≤ get y i*(j+i).factorial := by
  induction x generalizing j i y with
  | nil => simp [get]
  | cons x xs ih =>
    cases y with
    | nil => simp [covered] at a
    | cons y ys =>
      simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at a
      cases i with
      | zero => exact a.1
      | succ n => simpa only [get,show j+n.succ=j+1+n by omega] using ih a.2 n

def coverAll (x y : Ledger) :=
  (List.range 79).all fun k => covered 0 (lookup x k) (lookup y k)

theorem coveredScore {x y : Ledger} (a : coverAll x y=true)
    (u : Joint.Query) (hu : u.grant.ok) (p : ℕ → ℚ) (pp : ∀ i,0≤p i)
    (L : List Step) {H : ℕ} (small : H ≤ 78) (k : ℕ) :
    Return.score u p (Joint.packed (project (run L (prices x)) H k)) ≤
    Return.score u p (Joint.packed (project (run L (seed (limit y))) H k)) := by
  apply scoreCeiling u hu p pp
  intro c h m
  have b := covers (List.all_eq_true.mp a c (List.mem_range.mpr (by omega))) h
  rw [zero_add] at b
  unfold perRole lift limit
  rw [div_le_iff₀ (by positivity : (0:ℚ)<h.factorial),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast b
#print axioms coveredScore
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
