import Uniform2754RimArithmeticDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1200000

abbrev Rates := Cut → ℕ → ℕ → ℚ
def normalized (B : ℕ) (T : Moments) : Rates :=
  fun u c h => (T u c h : ℚ) / ((B : ℚ)^79 * 256^h)

/-- The rational kernel includes the fair target-direction mass via D=16*2025.
The primary factors carry an additional 1/256 apiece. -/
def rankRate (p : Pattern) (c f i : ℕ) : ℚ :=
  ((words.map fun z => z.2 * coeff p z.1 c f i).sum : ℚ) /
    (32400^(c+f+1) * 256^f)

def rationalRow (A : ℕ) (T : Rates) (p : Pattern) (v : Cut) (d c h : ℕ) : ℚ :=
  ((List.range (h+1)).map fun f =>
    (h.choose f : ℚ) *
      ((List.range (c+f+1)).map fun i =>
        rankRate p c f i *
          ((List.range (h-f+1)).map fun j =>
            ((h-f).choose j : ℚ) * (((A : ℚ)-d)/256)^(h-f-j) * T v i j).sum).sum).sum

private theorem throughSum {α : Type} (L : List α) (g : α → ℤ) (F : α → ℚ) (m : ℚ)
    (h : ∀ x ∈ L, (g x : ℚ) * m = F x) :
    ((L.map g).sum : ℚ) * m = (L.map F).sum := by
  induction L with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_mul]
    rw [h x (by simp),ih (by exact fun y hy => h y (by simp [hy]))]

private theorem throughScaledSum {α : Type} (L : List α) (g : α → ℤ) (F : α → ℚ) (m n : ℚ)
    (h : ∀ x ∈ L, (g x : ℚ) * m = n * F x) :
    ((L.map g).sum : ℚ) * m = n * (L.map F).sum := by
  induction L with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_mul,mul_add]
    rw [h x (by simp),ih (by exact fun y hy => h y (by simp [hy]))]

private theorem rankRate_eq (p : Pattern) (c f i : ℕ) (hc : c+f ≤ 78) :
    rankRate p c f i = (kernel p c f i : ℚ) / (32400^79 * 256^f) := by
  have e : (32400:ℚ)^79 = 32400^(78-c-f) * 32400^(c+f+1) := by
    rw [←pow_add,show 78-c-f+(c+f+1)=79 by omega]
  unfold rankRate kernel
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,e]
  field_simp

theorem contract_normalized (A B : ℕ) (T : Moments) (p : Pattern) (v : Cut)
    (d c h : ℕ) (hc : c+h ≤ 78) :
    (contract A T p v d c h : ℚ) / (((32400 * B : ℕ) : ℚ)^79 * 256^h) =
    rationalRow A (normalized B T) p v d c h := by
  unfold contract rationalRow
  rw [div_eq_mul_inv]
  apply throughSum
  intro f hf
  have bound := List.mem_range.mp hf
  rw [Int.cast_mul, Int.cast_natCast,mul_assoc]
  apply congrArg ((h.choose f : ℚ) * ·)
  apply throughSum
  intro i hi
  rw [Int.cast_mul, Int.cast_natCast,rankRate_eq _ _ _ _ (by omega),div_eq_mul_inv,
    mul_assoc,mul_assoc]
  apply congrArg ((kernel p c f i : ℚ) * ·)
  apply throughScaledSum
  intro j hj
  have jb := List.mem_range.mp hj
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_natCast,Nat.cast_mul,
    Nat.cast_ofNat,mul_pow,normalized,div_eq_mul_inv,mul_inv_rev]
  have q : (256:ℚ)^h = 256^f * 256^(h-f-j) * 256^j := by
    rw [←pow_add,←pow_add,show f+(h-f-j)+j=h by omega]
  rw [q,mul_inv_rev,mul_inv_rev]
  simp only [inv_pow]
  ring

def rationalTree (r : ℕ) : ℕ → (Branch → ℚ) → ℚ
  | 0, g => g ⟨false,0,0,0⟩ - g ⟨true,min 1 r,0,r-1⟩
  | n+1, g => rationalTree r n fun p => rationalTree r n fun q => g (join p q)

def rationalDirection (H : ℕ) (u : Cut) (turn : Bool) (g : Sym → Cut → ℕ → ℚ) : ℚ :=
  let v := if turn then u.swap else u
  rationalTree (H-2) 2 fun p =>
    let out : Cut := (v.1-1,p.left)
    g (p.used,v.2 == 0,v.1 == 0) (if turn then out.swap else out)
      (p.cost + max p.right (v.2-1))

def rationalSlots : List ℕ → Cut → (Pattern → Cut → ℕ → ℚ) → ℚ
  | [], u, g => g [] u 0
  | H::hs, u, g =>
    let f := fun s v d => rationalSlots hs v fun p w e => g (s::p) w (d+e)
    rationalDirection H u false f + rationalDirection H u true f

private theorem tree_cast (r n : ℕ) (g : Branch → ℤ) (m : ℚ) :
    (tree r n g : ℚ) / m = rationalTree r n (fun p => (g p : ℚ) / m) := by
  induction n generalizing g with
  | zero => simp only [tree,rationalTree,Int.cast_sub,sub_div]
  | succ n ih => simp only [tree,rationalTree,ih]

private theorem slots_cast (hs : List ℕ) (u : Cut) (g : Pattern → Cut → ℕ → ℤ) (m : ℚ) :
    (runSlots hs u g : ℚ) / m = rationalSlots hs u (fun p w d => (g p w d : ℚ) / m) := by
  induction hs generalizing u g with
  | nil => rfl
  | cons H hs ih =>
    simp only [runSlots, slot, directedSlot, rationalSlots, rationalDirection,
      Int.cast_add, add_div, tree_cast, ih]

def rationalBlock (hs : List ℕ) (A : ℕ) (T : Rates) : Rates :=
  fun u c h => rationalSlots hs u fun p v d => rationalRow A T p v d c h

theorem block_normalized (hs : List ℕ) (A B : ℕ) (T : Moments) (u : Cut)
    (c h : ℕ) (hc : c+h ≤ 78) :
    normalized (32400 * B) (block hs A T) u c h =
    rationalBlock hs A (normalized B T) u c h := by
  unfold normalized block rationalBlock
  rw [slots_cast]
  apply congrArg
  funext p v d
  exact contract_normalized A B T p v d c h hc

private theorem row_congr (A : ℕ) (T U : Rates) (p : Pattern) (v : Cut) (d c h : ℕ)
    (hc : c+h ≤ 78) (eq : ∀ u i j, i+j ≤ 78 → T u i j = U u i j) :
    rationalRow A T p v d c h = rationalRow A U p v d c h := by
  unfold rationalRow
  congr 1
  apply List.map_congr_left
  intro f hf
  have := List.mem_range.mp hf
  congr 2
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  congr 2
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  rw [eq v i j (by omega)]

theorem transfer_normalized (c h : ℕ) (hc : c+h ≤ 78) :
    transfer c h = rationalBlock [9,8,7,6] 179
      (rationalBlock [5,4,3,2] 56 (normalized 1020 guards)) (0,0) c h := by
  have e : transfer c h = normalized (32400 * (32400 * 1020)) earlier (0,0) c h := by
    unfold transfer denominator numerator normalized
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [e,earlier,block_normalized _ _ _ _ _ _ _ hc]
  unfold rationalBlock
  apply congrArg
  funext p v d
  apply row_congr _ _ _ _ _ _ _ _ hc
  exact block_normalized _ _ _ _

#print axioms transfer_normalized
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
