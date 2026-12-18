import Uniform2754RimArithmeticCenter
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
namespace GuardPack
set_option maxHeartbeats 1200000

def digit (x m : ℕ) := x / 1024^m % 1024

private theorem split_digits {α : Type} (L : List α) (f : α → ℕ) :
    (L.map f).sum = (L.map fun i => f i % 1024).sum +
      1024 * (L.map fun i => f i / 1024).sum := by
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    have h := Nat.mod_add_div (f z) 1024
    omega

private theorem div_sum {α : Type} (L : List α) (f : α → ℕ)
    (h : (L.map fun i => f i % 1024).sum < 1024) :
    (L.map f).sum / 1024 = (L.map fun i => f i / 1024).sum ∧
    (L.map f).sum % 1024 = (L.map fun i => f i % 1024).sum := by
  have e := split_digits L f
  omega

theorem digit_sum {α : Type} (L : List α) (f : α → ℕ) (m : ℕ)
    (h : ∀ i ≤ m, (L.map fun z => digit (f z) i).sum < 1024) :
    digit (L.map f).sum m = (L.map fun z => digit (f z) m).sum := by
  have e (i : ℕ) (hi : i ≤ m) :
      (L.map f).sum / 1024^i = (L.map fun z => f z / 1024^i).sum := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega)]
      exact (div_sum L (fun z => f z / 1024^i) (h i (by omega))).1
  unfold digit
  rw [e m (le_refl m)]
  exact (div_sum L (fun z => f z / 1024^m) (h m (le_refl m))).2

def bits (a b c : Bool) : ℕ :=
  (if a then 1 else 1+1024) * (if b then 1 else 1+1024^2) *
    (if c then 1 else (1+1024^4)*(1+1024^8))

theorem bits_eq (a b c : Bool) (m : ℕ) (h : m < 16) :
    digit (bits a b c) m = (passed [a,b,c,c] m).toNat := by
  have e : ∀ i : Fin 16, digit (bits a b c) i = (passed [a,b,c,c] i).toNat := by
    cases a <;> cases b <;> cases c <;> decide +kernel
  exact e ⟨m,h⟩

def mix (a b c d : Bool) : ℕ :=
  2 * bits false false true + bits a b c + bits true d c

theorem mix_eq (a b c d : Bool) (w m : ℕ) (hw : w ≤ 4) (hm : m < 16) :
    digit (w * mix a b c d) m =
      w * (2 * (passed [false,false,true,true] m).toNat +
        (passed [a,b,c,c] m).toNat + (passed [true,d,c,c] m).toNat) := by
  have e : ∀ v : Fin 5, ∀ i : Fin 16,
      digit (v.val * mix a b c d) i =
      v.val * (2 * (passed [false,false,true,true] i).toNat +
        (passed [a,b,c,c] i).toNat + (passed [true,d,c,c] i).toNat) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  exact e ⟨w,by omega⟩ ⟨m,hm⟩

end GuardPack
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
