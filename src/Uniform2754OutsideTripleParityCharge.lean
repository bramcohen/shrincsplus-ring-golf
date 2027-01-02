import Uniform2754OutsideTripleRepairReuse
import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Parity
open Finset Contacts
noncomputable section
set_option maxHeartbeats 1200000
section
open scoped Classical
variable {n : ℕ}

def encode (v : Fin (n+1) → Bool) : Bool × (Fin n → Bool) :=
  (v 0,fun i => v i.castSucc == v i.succ)

theorem unique : Function.Injective (encode (n:=n)) := by
  intro x y h
  have e := congrArg Prod.snd h
  funext i
  induction i using Fin.induction with
  | zero => exact congrArg Prod.fst h
  | succ j ih =>
    have b : (x j.castSucc == x j.succ) = (y j.castSucc == y j.succ) := congrFun e j
    rw [ih] at b
    cases a : y j.castSucc <;> cases c : x j.succ <;> cases d : y j.succ <;> simp [a,c,d] at b ⊢

def changeBits (n : ℕ) : (Fin (n+1) → Bool) ≃ Bool × (Fin n → Bool) := by
  apply Equiv.ofBijective encode
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨unique,?_⟩
  simp [pow_succ,mul_comm]

theorem mean (f : Fin n → Bool → ℚ) :
    (avg fun x : Fin (n+1) → Bool => ∏ i,f i ((encode x).2 i)) =
      ∏ i,(f i false + f i true)/2 := by
  have he (x) : encode ((changeBits n).symm x) = x := (changeBits n).apply_symm_apply x
  rw [avgCongr (changeBits n),avgProd]
  simp_rw [he]
  rw [avgConst]
  have p : (avg fun z : Fin n → Bool => ∏ j, f j (z j)) = ∏ j, avg (f j) := by
    simp only [avg,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,prod_const,card_univ]
    rw [Fintype.prod_sum]
  rw [p]
  apply prod_congr rfl
  intro i _
  simp [avg,add_comm]

/-- A competing choice of visit/send and entry is priced linearly on each
edge. The reduction by two requires the displayed common envelope. -/
theorem cover (paid : (Fin (n+1) → Bool) → ℚ) (skip same flip : Fin n → ℚ)
    (h : ∀ x, paid x ≤ ∏ i,(skip i + if (encode x).2 i then same i else flip i)) :
    avg paid ≤ ∏ i, (skip i + (same i+flip i)/2) := by
  apply (avgMono h).trans_eq
  rw [mean (fun i b => skip i + if b then same i else flip i)]
  apply prod_congr rfl
  intro i _
  simp
  <;> ring

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
theorem role {H : Type} {p : Tapes H} {w : Path} {t : ℕ} {h : H}
    (par : Repair.Parent p w t h (w.dir t)) :
    ((p.pos h (t+1+1)=Sibling w (t+1) ∨
      step (p.pos h (t+1)) (!(p.dir h (t+1)))=Sibling w (t+1)) →
      (w.dir t == w.dir (t+1)) = true) ∧
    (p.pos h (t+1+1)=w.site (t+1+1) → (w.dir t == w.dir (t+1)) = false) := by
  obtain ⟨v,s,e⟩ := Repair.nearRole par
  rw [v,s,e]
  cases w.dir t <;> cases w.dir (t+1) <;> simp

#print axioms cover
#print axioms role
end

def grant (n : ℕ) : ℚ := (1+1/64)^n - 1

theorem grantLower (n : ℕ) : (n:ℚ)/64 ≤ grant n := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℚ) ≤ 1/64) n
  unfold grant
  linarith only [h]

/-- An additional site and prescribed bit, with at most four units per
surviving label, when one target direction is forced. -/
theorem standalone {n : ℕ} (small : n ≤ 28) (a : ℚ)
    (ha : a ≤ ((n-3:ℕ):ℚ)*4/4096) : (a+0)/2 ≤ grant 1 := by
  have e : ((n-3:ℕ):ℚ) ≤ 25 := by exact_mod_cast (by omega : n-3 ≤ 25)
  unfold grant
  norm_num
  linarith

/-- Pay one of the alternative near and far charges on each adjacent
turn edge. Several offers on the edge give a sum, not independent bits. -/
theorem priced {n : ℕ} (paid : (Fin (n+1) → Bool) → ℚ)
    (skip same flip : Fin n → ℚ) (d : Fin n → ℕ)
    (nonneg : ∀ i, 0 ≤ skip i ∧ 0 ≤ same i ∧ 0 ≤ flip i)
    (side : ∀ i,same i + flip i ≤ d i * ((24274+1144:ℚ)/1000000))
    (bound : ∀ x, paid x ≤ ∏ i,(skip i + if (encode x).2 i then same i else flip i)) :
    avg paid ≤ ∏ i,(skip i + grant (d i)) := by
  apply (cover paid skip same flip bound).trans
  apply prod_le_prod
  · intro i _
    obtain ⟨a,b,c⟩ := nonneg i
    positivity
  intro i _
  apply add_le_add le_rfl
  exact le_trans (by linarith only [side i,Nat.cast_nonneg (α:=ℚ) (d i)]) (grantLower _)

#print axioms standalone
#print axioms priced
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Parity
