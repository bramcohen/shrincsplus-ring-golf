import Uniform2754IncompleteSideWideFlags
namespace Uniform2754.SideEval.Wide
variable {w n : ℕ}

def phase (d i : ℕ) := (2049 - (d * 2^i + 1024) % 2049) % 2049

theorem phaseNext (d i : ℕ) :
    (2*phase d i + 1024) % 2049 = phase d (i+1) := by
  unfold phase
  rw [pow_succ,←mul_assoc]
  generalize d * 2^i = x
  omega

theorem residueEq (hw : 17 ≤ w) (hn : n ≤ 2048) (i : ℕ) :
    residue w n i = vec w n (fun d => phase d i) := by
  induction i with
  | zero =>
    have e : 3074*ones w n-distances w n = vec w n (fun d => 3074-d) := by
      rw [distancesEq w n (by omega),onesEq w n (by omega),times,minus]
      · simp
      intro d hd
      simp only [id_eq,mul_one]
      omega
    rw [residue,e,reduceMod hw (by intros; omega)]
    apply same
    intro d hd
    simp only [phase,pow_zero,mul_one]
    omega
  | succ i ih =>
    let f := fun d => 2*phase d i + 1024
    have lim (d) (_ : d < n) : f d < 6147 := by
      unfold f phase
      omega
    have z : 2*residue w n i + 1024*ones w n = vec w n f := by
      rw [ih,onesEq w n (by omega),times,times,plus]
    have lim' (d) (hd : d < n) : reduceDigit (f d) < 4098 := by
      have := lim d hd
      unfold reduceDigit
      split <;> omega
    simp only [residue,z,reduceEq hw lim,reduceMod hw lim']
    apply same
    intro d hd
    rw [←phaseNext]
    unfold reduceDigit f
    split <;> omega

theorem offsetEq (d i half x : ℕ) (hs : 2*half ≤ 2049) :
    (phase d i + (2049-2*half)) % 2049 =
      (2*x*half % 2049 + 2049 -
        (half + ((2*x+1)*half + d*2^i) + 1024) % 2049) % 2049 := by
  unfold phase
  rw [add_mul,one_mul]
  generalize 2*x*half = a
  generalize d*2^i = b
  omega

#print axioms offsetEq
#print axioms residueEq
end Uniform2754.SideEval.Wide
