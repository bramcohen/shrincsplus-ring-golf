import Uniform2754RimArithmeticScaleReducedCap
import Uniform2754RimArithmeticScaleReducedSwap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Cap
set_option maxHeartbeats 1200000

def Small (u : Cut) (k : ℕ) := u.1 ≤ k ∧ u.2 ≤ k

private theorem tree_congr (r n : ℕ) (g h : Branch → ℤ)
    (e : ∀ p, p.left ≤ min 1 r + n → g p = h p) : tree r n g = tree r n h := by
  induction n generalizing g h with
  | zero => rw [tree,tree,e _ (Nat.zero_le _),e _ (by simp)]
  | succ n ih =>
    rw [tree,tree]
    apply ih
    intro p hp
    apply ih
    intro q _
    apply e
    change p.left + p.used.toNat ≤ _
    cases z : p.used <;> simp <;> omega

def nextCut (k H : ℕ) := max (k-1) (min 1 (H-2) + 2)

private theorem direction_congr (H k : ℕ) (u : Cut) (t : Bool)
    (g h : Sym → Cut → ℕ → ℤ) (hu : Small u k)
    (e : ∀ s v d, Small v (nextCut k H) → g s v d = h s v d) :
    directedSlot H u t g = directedSlot H u t h := by
  unfold directedSlot
  apply tree_congr
  intro p hp
  apply e
  unfold Small at *
  cases t <;> simp [nextCut] <;> omega

def reach : List ℕ → ℕ → ℕ
  | [], k => k
  | H::hs, k => reach hs (nextCut k H)

private theorem run_congr (hs : List ℕ) (k : ℕ) (u : Cut)
    (g h : Pattern → Cut → ℕ → ℤ) (hu : Small u k)
    (e : ∀ p v d, Small v (reach hs k) → g p v d = h p v d) :
    runSlots hs u g = runSlots hs u h := by
  induction hs generalizing k u g h with
  | nil => exact e [] u 0 hu
  | cons H hs ih =>
    have aux (t : Bool) : directedSlot H u t
        (fun s v d => runSlots hs v fun p w z => g (s::p) w (d+z)) =
        directedSlot H u t (fun s v d => runSlots hs v fun p w z => h (s::p) w (d+z)) := by
      apply direction_congr _ _ _ _ _ _ hu
      intro s v d hv
      apply ih _ _ _ _ hv
      exact fun p w z hw => e (s::p) w (d+z) hw
    exact congrArg₂ (· + ·) (aux false) (aux true)

def Matches (k n : ℕ) (T U : Moments) : Prop :=
  ∀ v, Small v k → ∀ i j, i+j ≤ n → T v i j = U v i j

theorem replace (hs : List ℕ) (k n A : ℕ) (T U : Moments) (u : Cut)
    (c h : ℕ) (hu : Small u k) (hc : c+h ≤ n)
    (e : Matches (reach hs k) n T U) :
    block n hs A T u c h = block n hs A U u c h := by
  unfold block
  apply run_congr _ _ _ _ _ hu
  intro p v d hv
  apply contract_congr _ _ _ _ _ _ _ _ _ hc
  exact fun i j hij => e v hv i j (hij.trans hc)

theorem replace_later (n : ℕ) (G : Moments) (e : Matches 2 n G (guards n)) :
    Matches 3 n (block n [5,4,3,2] 56 G) (later n) :=
  fun u hu c h hc => replace [5,4,3,2] 3 n 56 _ _ u c h hu hc e

theorem replace_numerator (n : ℕ) (L : Moments) (e : Matches 3 n L (later n))
    (c h : ℕ) (hc : c+h ≤ n) :
    block n [9,8,7,6] 179 L (0,0) c h = numerator n c h :=
  replace [9,8,7,6] 0 n 179 _ _ _ c h ⟨le_rfl,le_rfl⟩ hc e

/-- A physical list of degree rows, with only ascending cuts used.
Each row fixes the center degree and is indexed by the alias degree. -/
abbrev Grid := List (List ℤ)

def lookup (_k n : ℕ) (rows : Grid) : Moments := fun u c h =>
  let i := min u.1 u.2
  let j := max u.1 u.2
  let line := (j*(j+1)/2+i)*(n+1)+c
  ((rows[line]?).getD [])[h]?.getD 0

theorem sorted_matches (k n : ℕ) (rows : Grid) (T : Moments)
    (sym : ∀ v i j, i+j ≤ n → T v.swap i j = T v i j)
    (e : ∀ a b, a ≤ b → b ≤ k → ∀ i j, i+j ≤ n →
      lookup k n rows (a,b) i j = T (a,b) i j) :
    Matches k n (lookup k n rows) T := by
  intro v hv i j hij
  rcases v with ⟨a,b⟩
  by_cases h : a ≤ b
  · exact e a b h hv.2 i j hij
  have z : lookup k n rows (a,b) i j = lookup k n rows (b,a) i j := by
    simp only [lookup,min_comm a b,max_comm a b]
  rw [z,e b a (by omega) hv.1 i j hij]
  exact sym (a,b) i j hij

theorem guards_swap (n : ℕ) (hn : n ≤ 78) (v : Cut) (i j : ℕ) (h : i+j ≤ n) :
    guards n v.swap i j = guards n v i j := by
  have e := RimArithmetic.guards_swap v i j
  rw [guards_eq n _ _ _ h hn,guards_eq n _ _ _ h hn] at e
  exact mul_left_cancel₀ (by positivity) e

theorem later_swap (n : ℕ) (hn : n ≤ 78) (v : Cut) (i j : ℕ) (h : i+j ≤ n) :
    later n v.swap i j = later n v i j := by
  have e := RimArithmetic.later_swap v i j
  rw [later_eq n _ _ _ h hn,later_eq n _ _ _ h hn] at e
  exact mul_left_cancel₀ (by positivity) e

/-- Two triangular tables suffice for the original normalized transfer.
Only the ascending half of each cut square needs a certificate. -/
theorem transfer_grid (n : ℕ) (hn : n ≤ 78) (G L : Grid)
    (hg : ∀ a b, a ≤ b → b ≤ 2 → ∀ i j, i+j ≤ n →
      lookup 2 n G (a,b) i j = guards n (a,b) i j)
    (hl : ∀ a b, a ≤ b → b ≤ 3 → ∀ i j, i+j ≤ n →
      lookup 3 n L (a,b) i j = block n [5,4,3,2] 56 (lookup 2 n G) (a,b) i j)
    (c h : ℕ) (hc : c+h ≤ n) :
    transfer c h =
      (block n [9,8,7,6] 179 (lookup 3 n L) (0,0) c h : ℚ) / denominator n h := by
  have e := replace_later n _ (sorted_matches 2 n G _ (guards_swap n hn) hg)
  have f := sorted_matches 3 n L _ (later_swap n hn) (by
    intro a b hab hb i j hij
    exact (hl a b hab hb i j hij).trans (e (a,b) ⟨hab.trans hb,hb⟩ i j hij))
  rw [replace_numerator n _ f c h hc,transfer_eq n c h hc hn]

/-- Cuts 22 and 33 cannot occur after the first block. -/
def Active (v : Cut) := Small v 3 ∧ (v.1 = v.2 → v.1 ≤ 1)

private theorem tree6_congr (g h : Branch → ℤ)
    (e : ∀ p, p.left ≤ 3 → p.left ≠ 2 → g p = h p) :
    tree 4 2 g = tree 4 2 h := by
  simp only [tree]
  repeat' first | apply congrArg₂ (· - ·) | apply e <;> decide

private theorem dir6_congr (u : Cut) (t : Bool) (g h : Sym → Cut → ℕ → ℤ)
    (hu : Small u 3) (e : ∀ s v d, Active v → g s v d = h s v d) :
    directedSlot 6 u t g = directedSlot 6 u t h := by
  unfold directedSlot
  apply tree6_congr
  intro p hp hn
  apply e
  unfold Active
  unfold Small at *
  cases t <;> simp <;> omega

private theorem last6 (hs : List ℕ) (u : Cut) (g : Pattern → Cut → ℕ → ℤ) :
    runSlots (hs ++ [6]) u g = runSlots hs u (fun p v d =>
      slot 6 v (fun s w z => g (p ++ [s]) w (d+z))) := by
  induction hs generalizing u g with
  | nil => simp [runSlots]
  | cons H hs ih => simp only [List.cons_append,runSlots,ih,List.cons_append,Nat.add_assoc]

theorem replace_active (n : ℕ) (L : Moments)
    (e : ∀ v, Active v → ∀ i j, i+j ≤ n → L v i j = later n v i j)
    (c h : ℕ) (hc : c+h ≤ n) :
    block n [9,8,7,6] 179 L (0,0) c h = numerator n c h := by
  unfold numerator block
  rw [show [9,8,7,6] = [9,8,7] ++ [6] by rfl,last6,last6]
  apply run_congr _ 0 _ _ _ ⟨le_rfl,le_rfl⟩
  intro p v d hv
  unfold slot
  apply congrArg₂ (· + ·)
  all_goals
    apply dir6_congr _ _ _ _ hv
    intro s w z hw
    apply contract_congr _ _ _ _ _ _ _ _ _ hc
    exact fun i j hij => e w hw i j (hij.trans hc)

theorem transfer_active (n : ℕ) (hn : n ≤ 78) (G L : Grid)
    (hg : ∀ a b, a ≤ b → b ≤ 2 → ∀ i j, i+j ≤ n →
      lookup 2 n G (a,b) i j = guards n (a,b) i j)
    (hl : ∀ a b, a ≤ b → Active (a,b) → ∀ i j, i+j ≤ n →
      lookup 3 n L (a,b) i j = block n [5,4,3,2] 56 (lookup 2 n G) (a,b) i j)
    (c h : ℕ) (hc : c+h ≤ n) :
    transfer c h =
      (block n [9,8,7,6] 179 (lookup 3 n L) (0,0) c h : ℚ) / denominator n h := by
  have e := replace_later n _ (sorted_matches 2 n G _ (guards_swap n hn) hg)
  rw [transfer_eq n c h hc hn,replace_active n _ _ c h hc]
  intro v hv i j hij
  rcases v with ⟨a,b⟩
  by_cases h : a ≤ b
  · exact (hl a b h hv i j hij).trans (e _ hv.1 i j hij)
  have hw : Active (b,a) := ⟨⟨hv.1.2,hv.1.1⟩,by simp only; omega⟩
  have z : lookup 3 n L (a,b) i j = lookup 3 n L (b,a) i j := by
    simp only [lookup,min_comm a b,max_comm a b]
  rw [z,hl b a (by omega) hw i j hij,e _ hw.1 i j hij]
  exact later_swap n hn (a,b) i j hij

#print axioms transfer_active
#print axioms transfer_grid
#print axioms replace_numerator
#print axioms later_swap
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Cap
