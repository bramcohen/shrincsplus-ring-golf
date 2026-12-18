import Uniform2754RimArithmeticFusion
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
open Finset
set_option maxRecDepth 2000
set_option maxHeartbeats 150000

private theorem sum_mod {α : Type} (L : List α) (g h : α → ℕ) (m : ℕ)
    (e : ∀ a, g a ≡ h a [MOD m]) : (L.map g).sum ≡ (L.map h).sum [MOD m] := by
  induction L with
  | nil => exact Nat.ModEq.refl _
  | cons z L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact (e z).add ih

theorem mass (p : Pattern) (c f B : ℕ) (h : packedRanks p c f 1 < B-1) :
    packedRanks p c f B % (B-1) = packedRanks p c f 1 := by
  have e : B ≡ 1 [MOD B-1] := by
    have he : 1+(B-1)*1 = B := by omega
    have r : 1+(B-1)*1 ≡ 1 [MOD B-1] := by
      unfold Nat.ModEq; rw [Nat.add_mul_mod_self_left]
    rw [he] at r
    exact r
  refine Eq.trans ?_ (Nat.mod_eq_of_lt h)
  apply sum_mod
  intro z
  have ha := Nat.ModEq.add_left (a p z.1) (Nat.ModEq.mul_left (b p z.1) e)
  have hx := Nat.ModEq.add_left (x 0 p z.1) (Nat.ModEq.mul_left (y 0 p z.1) e)
  exact (Nat.ModEq.mul_left z.2 (ha.pow c)).mul (hx.pow f)

private theorem cut_rev {q : Seq} {s n d B : ℕ} (hd : d ≤ n)
    (h : ∀ i ≤ n, |q i| ≤ (s:ℤ)) (hb : 2*s < B) :
    reverseDigits s B q n / B^(n-d) = reverseDigits s B q d := by
  induction n with
  | zero => simp [show d=0 by omega]
  | succ n ih =>
    by_cases he : d=n+1
    · simp [he]
    have hi := (abs_le.mp (h (n+1) le_rfl)).2
    have ht : (q (n+1) + s).toNat < B := by omega
    rw [reverseDigits,show n+1-d = n-d+1 by omega,pow_succ',← Nat.div_div_eq_div_mul,
        add_comm,mul_comm _ B,Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt ht,zero_add]
    exact ih (by omega) (fun i hi => h i (by omega))

def safe (w d s : ℕ) := 2^Reduced.width d * ((d+1)*(2*s)+1) + 1 ≤ 2^w
instance (w d s : ℕ) : Decidable (safe w d s) := by unfold safe; infer_instance

def extract (w n d K : ℕ) (x : Data) : ℤ :=
  let r := unsigned (2^w) n x >>> (w*(n-d))
  let a := ((K*r) >>> (w*d)) &&& (2^w-1)
  (a:ℤ) - ((K % (2^w-1):ℕ):ℤ)*x.2

theorem extract_ok {n w c f : ℕ} {q : Seq} {x : Data} {p : Pattern}
    (hp : p.length = 4) (hc : c+f ≤ n)
    (hx : Valid (2^w) n q x) (hs : safe w (c+f) x.2) :
    extract w n (c+f) (packedRanks p c f (2^w)) x =
      signedDotDigit (c+f) x.2 (2^w) (packedRanks p c f (2^w)) (packedRanks p c f 1) q := by
  have hm := Reduced.mass_lt p (c+f) c f hp le_rfl
  rw [poolPoly_eval] at hm
  unfold safe at hs
  have h₁ := Nat.le_mul_of_pos_right (2^Reduced.width (c+f))
    (show 0 < (c+f+1)*(2*x.2)+1 by omega)
  have h₂ := Nat.le_mul_of_pos_left ((c+f+1)*(2*x.2)+1)
    (show 0 < 2^Reduced.width (c+f) by positivity)
  have h₃ := Nat.le_mul_of_pos_left (2*x.2) (show 0 < c+f+1 by omega)
  simp only [extract,signedDotDigit,unsigned_eq hx,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow,pow_mul,cut_rev hc hx.2 (by omega : 2*x.2 < 2^w),
    mass p c f (2^w) (by omega)]

private theorem toList (n : ℕ) (g : ℕ → ℤ) :
    (∑ i ∈ range n, g i) = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [sum_range_succ,List.range_succ,ih]

theorem product_ok {n w c f : ℕ} {q : Seq} {x : Data} {p : Pattern}
    (hp : p.length = 4) (hc : c+f ≤ n)
    (hx : Valid (2^w) n q x) (hs : safe w (c+f) x.2) :
    (32400:ℤ)^(n-c-f) * extract w n (c+f) (packedRanks p c f (2^w)) x =
      ((List.range (c+f+1)).map fun i => (Cap.kernel n p c f i : ℤ) * q i).sum := by
  have hb : (poolPoly p c f words).eval 1 * reverseDigits x.2 1 q (c+f) < 2^w := by
    have hm := Reduced.mass_lt p (c+f) c f hp le_rfl
    have hr := reverseDigits_le x.2 q (c+f) (fun i hi => hx.2 i (hi.trans hc))
    exact lt_of_le_of_lt (Nat.mul_le_mul hm.le hr) (lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.lt_of_succ_le hs))
  rw [extract_ok hp hc hx hs,←poolPoly_eval,←poolPoly_eval,
    signedDotDigit_eq _ _ _ _ _ (poolPoly_degree p c f words)
      (fun i hi => by have := (abs_le.mp (hx.2 i (hi.trans hc))).1; omega) hb,
    Finset.mul_sum,toList]
  simp only [poolPoly_coeff,Cap.kernel,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

#print axioms product_ok
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
