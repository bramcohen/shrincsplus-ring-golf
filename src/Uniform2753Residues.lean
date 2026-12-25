import Alias29PortNode
open Finset BigOperators ShrincsGolfCandidate.Match
namespace Uniform2753.Residues
noncomputable section
set_option maxHeartbeats 1400000
variable {V R : Type} [Fintype V] [Fintype R] [DecidableEq R] [Nonempty V] [Nonempty R]

theorem distort (f : V → R) (q : ℕ) (hq : ∀ r, #{v | f v = r} ≤ q)
    (g : R → ℝ) (hg : ∀ r, 0 ≤ g r) :
    (𝔼 v, g (f v)) ≤ ((q:ℝ)*Fintype.card R/Fintype.card V) * (𝔼 r, g r) := by
  have hs : ∑ v, g (f v) ≤ q * ∑ r, g r := by
    rw [← sum_fiberwise (s := univ) (g := f) (f := fun a => g (f a)),mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [sum_congr rfl (g := fun _ => g r) (fun a ha => by rw [(mem_filter.1 ha).2]),
      sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq r) (hg r)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  refine (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq ?_
  have hR : (Fintype.card R:ℝ) ≠ 0 := by positivity
  field_simp

theorem listBound (f : V → R) (q : ℕ) (hq : ∀ r, #{v | f v = r} ≤ q)
    (n : ℕ) (g : (Fin n → R) → ℝ) (hg : ∀ r, 0 ≤ g r) :
    (𝔼 v : Fin n → V, g (f ∘ v)) ≤ ((q:ℝ)*Fintype.card R/Fintype.card V)^n * (𝔼 r, g r) := by
  let proj := fun v : Fin n → V => f ∘ v
  have h : ∀ r, #{v | proj v = r} ≤ q^n := by
    intro r
    have e : ({v | proj v = r} : Finset (Fin n → V)) =
        Fintype.piFinset (fun i => {x | f x = r i}) := by
      ext v
      simp [Fintype.mem_piFinset,proj,funext_iff]
    rw [e,Fintype.card_piFinset]
    exact (prod_le_prod' (fun i _ => hq (r i))).trans_eq (by simp)
  have u := distort proj (q^n) h g hg
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow,mul_pow,proj] using u

theorem pairBound (f : V → R) (q : ℕ) (hq : ∀ r, #{v | f v = r} ≤ q)
    (n T : ℕ) :
    pr (fun v : (Fin n → V) × (Fin n → V) => cnt (f ∘ v.1) (f ∘ v.2) < T) ≤
      ((q:ℝ)*Fintype.card R/Fintype.card V)^(n+n) * pT R n n T := by
  let g := fun a b : Fin n → R => @ite ℝ (cnt a b < T) (Classical.propDecidable _) 1 0
  have hg : ∀ a b, 0 ≤ g a b := by intros; unfold g; split <;> norm_num
  let c := ((q:ℝ)*Fintype.card R/Fintype.card V)^n
  have hc : 0 ≤ c := by unfold c;positivity
  unfold pT pr
  rw [ex_prod,ex_prod,pow_add,mul_assoc]
  refine le_trans (b:=(𝔼 a : Fin n → V, c * (𝔼 b, g (f ∘ a) b))) ?_ ?_
  · refine ex_le_ex fun a => ?_
    simpa [g] using listBound f q hq n (g (f ∘ a)) (hg _)
  · rw [← Finset.mul_expect]
    refine mul_le_mul_of_nonneg_left ?_ hc
    simpa [g] using listBound f q hq n (fun a => 𝔼 b, g a b)
      (fun a => Finset.expect_nonneg fun b _ => hg a b)

def residue (N m : ℕ) (hm : 0 < m) (v : Fin N) : Fin m :=
  ⟨v.val % m, Nat.mod_lt _ hm⟩

theorem buckets (N m : ℕ) (hm : 0 < m) (r : Fin m) :
    #{v | residue N m hm v = r} ≤ N/m+1 := by
  suffices h : #{v | residue N m hm v = r} ≤ #(range (N/m+1)) by simpa using h
  apply card_le_card_of_injOn (fun v : Fin N => v.val/m)
  · exact fun v _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right v.isLt.le))
  intro u hu v hv e
  have h := congrArg Fin.val (((mem_filter.mp hu).2).trans ((mem_filter.mp hv).2).symm)
  change u.val % m = v.val % m at h
  apply Fin.ext
  calc
    u.val = u.val%m + m*(u.val/m) := (Nat.mod_add_div _ _).symm
    _ = v.val%m + m*(v.val/m) := by rw [h,show u.val/m = v.val/m from e]
    _ = v.val := Nat.mod_add_div _ _

theorem amplify (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1 + 1/2^40) (n : ℕ)
    (hn : n ≤ 32000) : a ^ n ≤ 4096 / 4095 := by
  have e : ∀ j : ℕ, j ≤ n → a ^ j * (1 - j / (2:ℝ)^40) ≤ 1 := by
    intro j hjn
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      rw [pow_succ,mul_assoc]
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast
      have hj : (j:ℝ)+1 ≤ 32000 := by exact_mod_cast (hjn.trans hn)
      have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ 1 - ((j:ℝ)+1)/2^40 by linarith)
      linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hn' : (n:ℝ) ≤ 32000 := by exact_mod_cast hn
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [e n le_rfl,show 0 ≤ a^n by positivity]
#print axioms pairBound
end
end Uniform2753.Residues

namespace Uniform2753.Residues
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def limb (N l : ℕ) (x : Fin (N) × Fin (2^l)) : Fin (131 * 2^l) :=
  finProdFinEquiv (residue _ 131 (by decide) x.1,x.2)

theorem limbCard (N l : ℕ) (r : Fin (131 * 2^l)) :
    #{v | limb N l v = r} ≤ N/131+1 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=131) (n:=2^l)).surjective r
  refine le_trans ?_ (buckets (N) 131 (by decide) a)
  apply card_le_card_of_injOn (fun v => v.1)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst ((finProdFinEquiv (m:=131) (n:=2^l)).injective (mem_filter.mp hx).2)⟩
  intro x hx y hy h
  exact Prod.ext h (congrArg (fun z : Fin 131 × Fin (2^l) => z.2) ((finProdFinEquiv (m:=131) (n:=2^l)).injective
    (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)))

def matchLabel (N l m : ℕ) (hm : 0 < m) (x : Fin (N) × Fin (2^l)) :=
  residue _ m hm (limb N l x)

theorem labelCard (N l m : ℕ) (hm : 0 < m) (r : Fin m) :
    #{v | matchLabel N l m hm v = r} ≤ (131*2^l/m+1)*(N/131+1) := by
  unfold matchLabel
  rw [card_eq_sum_card_fiberwise (f:=limb N l)
    (t:={v | residue (131*2^l) m hm v = r}) (by
      intro v hv; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)]
  refine le_trans (sum_le_sum (g:=fun _ => N/131+1) ?_) ?_
  · intro v _
    refine le_trans (card_le_card ?_) (limbCard N l v)
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (buckets _ _ hm r)

theorem transfer {m n T e l : ℕ} (hm : 0 < m) (hn : n ≤ 16000)
    (ratio : ((131*2^l/m+1)*(2^64/131+1)*m)*2^40 ≤ (2^40+1)*(2^64*2^l))
    (h : pT (Fin m) n n T ≤ 1023 / 2 ^ (e+10)) :
    pr (fun v : (Fin n → Fin (2^64) × Fin (2^l)) × (Fin n → Fin (2^64) × Fin (2^l)) =>
      cnt (matchLabel (2^64) l m hm ∘ v.1) (matchLabel (2^64) l m hm ∘ v.2) < T) ≤
      4093 / 2^(e+12) := by
  let : NeZero m := ⟨hm.ne'⟩
  have z := pairBound _ _ (labelCard (2^64) l m hm) n T
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at z
  refine z.trans ?_
  have hq : (((131*2^l/m+1)*(2^64/131+1):ℕ):ℝ)*m/((2^64*2^l:ℕ):ℝ) ≤ 1+1/2^40 := by
    rw [div_le_iff₀ (by positivity)]
    have a := (Nat.cast_le (α:=ℝ)).mpr ratio
    push_cast at a ⊢
    linarith
  have h1 := amplify _ (by positivity) hq (n+n) (by omega)
  refine (mul_le_mul h1 h (pr_nonneg _) (by norm_num)).trans ?_
  rw [pow_add,pow_add]
  field_simp
  norm_num
#print axioms transfer
end
end Uniform2753.Residues
