import Uniform2754RimArithmeticCenter
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
namespace GuardPack
set_option maxHeartbeats 1600000
section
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

end

def entry (g q : GuardRank) : ℕ :=
  q.w * mix (q.j ≥ g.j) (q.k ≥ g.k) (q.i ≥ g.i) (q.j = 13 ∧ g.k = 0)

def packed (g : GuardRank) : ℕ := (guardRanks.map (entry g)).sum

theorem allWeights : (guardRanks.all fun q => decide (q.w ≤ 4)) = true := by decide +kernel

theorem entry_eq (g q : GuardRank) (hq : q ∈ guardRanks) (m : ℕ) (hm : m < 16) :
    digit (entry g q) m = q.w * (2 * (passed [false,false,true,true] m).toNat +
      (passed [decide (q.j ≥ g.j),decide (q.k ≥ g.k),decide (q.i ≥ g.i),decide (q.i ≥ g.i)] m).toNat +
      (passed [true,decide (q.j = 13 ∧ g.k = 0),decide (q.i ≥ g.i),decide (q.i ≥ g.i)] m).toNat) :=
  mix_eq _ _ _ _ _ _ (of_decide_eq_true (List.all_eq_true.mp allWeights q hq)) hm

theorem avoid_eq (g : GuardRank) (m : ℕ) (hm : m < 16) :
    centerAvoid g m = digit (packed g) m := by
  unfold packed
  rw [digit_sum]
  · unfold centerAvoid
    congr 1
    apply List.map_congr_left
    intro q hq
    exact (entry_eq g q hq m hm).symm
  intro i hi
  have e (L : List GuardRank) (h : ∀ q ∈ L, q ∈ guardRanks) :
      (L.map fun q => digit (entry g q) i).sum ≤ 4 * (L.map GuardRank.w).sum := by
    induction L with
    | nil => simp
    | cons q L ih =>
      have z := ih (fun q hq => h q (by simp [hq]))
      have b (a b c : Bool) : q.w * (2*a.toNat+b.toNat+c.toNat) ≤ 4*q.w := by
        cases a <;> cases b <;> cases c <;> simp <;> omega
      simp only [List.map_cons,List.sum_cons,entry_eq g q (h q (by simp)) i (by omega),mul_add 4 q.w]
      exact Nat.add_le_add (b _ _ _) z
  have h := e guardRanks (fun q hq => hq)
  rw [rankSanity.1] at h
  omega

def weigh (c : ℕ) (z : ℕ × ℕ) : ℤ :=
  (z.1:ℤ) * (4 * sift (fun m => (digit z.2 m : ℤ)^c))

theorem packed_eq (c : ℕ) :
    centerGuard c =
    ((guardRanks.map fun g => (g.w,packed g)).map (weigh c)).sum * 1020^(78-c) := by
  simp only [centerGuard,List.map_map,Function.comp_def,weigh]
  apply congrArg (fun z : List ℤ => z.sum * 1020^(78-c))
  apply List.map_congr_left
  intro g _
  unfold sift
  apply congrArg (fun z : List ℤ => (g.w:ℤ) * (4 * z.sum))
  apply List.map_congr_left
  intro i hi
  simp only [avoid_eq g i (List.mem_range.mp hi)]
end GuardPack
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
