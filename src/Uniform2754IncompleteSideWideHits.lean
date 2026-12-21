import Uniform2754IncompleteSideWideResidue
import Uniform2754IncompleteSideNumbers

namespace Uniform2754.SideEval.Wide
set_option maxHeartbeats 2400000
variable {w n : ℕ} {f g : ℕ → ℕ}

theorem constEq (hw : 17 ≤ w) (a : ℕ) :
    a*ones w n = vec w n (fun _ => a) := by
  rw [onesEq w n (by omega),times]
  simp

theorem clipEq (hw : 17 ≤ w) (hf : ∀ i < n, f i < 65536) (hg : ∀ i < n, g i < 65536) :
    vec w n f - sub0 (ones w n) (vec w n f) (vec w n g) =
      vec w n (fun i => min (f i) (g i)) := by
  rw [sub0Eq hw hf hg,minus (fun _ _ => Nat.sub_le _ _)]
  exact same fun _ _ => by omega

theorem partsEq (hw : 17 ≤ w) (hf : ∀ i < n, f i < 2049)
    (s t : ℕ) (hs : s ≤ 1024) (ht : t ≤ 2049) :
    let o := ones w n
    let a := vec w n f
    let v := sub0 o (t*o) a
    let u := sub0 o (a+s*o) (2049*o)
    (v-sub0 o v (s*o)) + (u-sub0 o u (t*o)) =
      vec w n (fun d => min (t-f d) s + min t (f d+s-2049)) := by
  have small (d) (hd : d < n) := (hf d hd).trans (by decide : 2049 < 65536)
  have st (d) (hd : d < n) : f d + s < 65536 := by have := hf d hd; omega
  dsimp only
  simp only [constEq hw,plus]
  rw [sub0Eq hw (fun _ _ => by omega) small,sub0Eq hw st (fun _ _ => by decide),
    clipEq hw (fun _ _ => by omega) (fun _ _ => by omega),
    clipEq hw (fun d hd => by have := hf d hd; omega) (fun _ _ => by omega),plus]
  exact same fun _ _ => by omega

theorem hitsEq (hw : 17 ≤ w) (hn : n ≤ 2048)
    {L j i : ℕ} (hj : j ≤ 10) (hi : i < j) (hl : L*2^i ≤ 2048) (x : ℕ) :
    hits w n L j i = vec w n
      (fun d => count L ((2*x+1)*2^(10-j)+d) j x i) := by
  let half := 2^(10-j+i)
  have hs : 2*half ≤ 1024 := by
    have e : half ≤ 2^9 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10-j+i ≤ 9)
    omega
  have es : (2:ℕ)^(11-j+i) = 2*half := by
    rw [show 11-j+i = 10-j+i+1 by omega,pow_succ']
  let f := fun d => (phase d i + (2049-2*half)) % 2049
  have a : reduceW (ones w n) (residue w n i + ones w n*(2049-2*half)) = vec w n f := by
    rw [residueEq hw hn,mul_comm (ones w n),constEq hw,plus,reduceMod hw]
    intro d hd
    unfold phase
    omega
  have hf (d) (_ : d < n) : f d < 2049 := Nat.mod_lt _ (by decide)
  simp only [hits,es,a]
  rw [partsEq hw hf _ _ hs (by omega)]
  apply same
  intro d hd
  have eq : ((2*x+1)*2^(10-j)+d)*2^i = (2*x+1)*half + d*2^i := by
    unfold half
    rw [add_mul,mul_assoc,pow_add]
  simp only [f,count]
  rw [offsetEq d i half x (by omega),eq,if_neg (show ¬2049 ≤ 2*half by omega)]

#print axioms hitsEq
end Uniform2754.SideEval.Wide
