import RootGuardCertMasks
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 5000

def hitsPow (n : ℕ) (l : List (ℕ × ℕ)) := (l.map fun p => p.1 * p.2^n).sum
def lost (n : ℕ) (l : List (ℕ × ℕ)) : ℚ := 4 * hitsPow n l

def flag (g h : Guard) (d : ℕ) : ℚ := if test g h d then 0 else 1
def pick (v : Bool) (x : ℚ) := if v then x else 1
theorem unpack (m : Mask) (g h : Guard) : (event m g h : ℚ) =
    pick m.1 (flag g h 0) * pick m.2.1 (flag g h 1) * pick m.2.2 (flag g h 2) := by
  obtain ⟨a,b,c⟩ := m
  by_cases ha : test g h 0 <;> by_cases hb : test g h 1 <;> by_cases hc : test g h 2 <;>
    cases a <;> cases b <;> cases c <;> simp [ha,hb,hc,event,choose3,fails,pick,flag]

def dropMask {n : ℕ} (m : Mask) (g : Guard) (z : Fin n → Guard) := ∏ i, (event m g (z i) : ℚ)

theorem expand {n : ℕ} (g : Guard) (z : Fin n → Guard) :
    (if passesGuard z g then (1:ℚ) else 0) =
    1 - dropMask (true,false,false) g z - dropMask (false,true,false) g z -
      dropMask (false,false,true) g z + dropMask (true,true,false) g z +
      dropMask (true,false,true) g z + dropMask (false,true,true) g z -
      dropMask (true,true,true) g z := by
  have e : (if passesGuard z g then (1:ℚ) else 0) =
      ∏ d : Fin 3, (1 - ∏ i, flag g (z i) d.val) := by
    have t := point z (fun _ : Fin 1 => g)
    rw [Fintype.prod_prod_type] at t
    simpa only [Fin.prod_univ_one,miss,flag] using t
  rw [e,Fin.prod_univ_three]
  simp only [dropMask,unpack,pick,if_true,Bool.false_eq_true,if_false,one_mul,mul_one,prod_mul_distrib]
  ring_nf; rfl

theorem loss (n : ℕ) (m : Mask) :
    (∑ g, ∑ z : Fin n → Guard, dropMask m g z) = lost n (data m) := by
  have e (g : Guard) : (∑ z : Fin n → Guard, dropMask m g z) = ((col m (digitsOf 14 g.2.val) : ℚ)^n) := by
    unfold dropMask
    rw [← Fintype.prod_sum (fun (_ : Fin n) h => (event m g h : ℚ)),←grouped m g]
    simp only [prod_const,card_univ,Fintype.card_fin,Nat.cast_sum]
  simp_rw [e]
  have h : (∑ x : Rank, (col m (digitsOf 14 x.val))^n) = hitsPow n (data m) := by
    simpa [hitsPow,data,List.map_map,Function.comp_def] using rankWeight (fun x => (col m x)^n)
  unfold lost
  rw [←h,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_sum,Nat.cast_pow,Fintype.card_fin]
  rfl

def calcMean (n : ℕ) : ℚ :=
  (1020 * 1020^n - lost n c1 - lost n c2 - lost n c4 +
    lost n c3 + lost n c5 + lost n c6 - lost n c7) / 1020 / 1020^n

theorem linked (n : ℕ) : law n id = calcMean n := by
  unfold law ratio umean
  simp only [id_eq,←sum_div]
  rw [sum_comm]
  simp_rw [expand]
  simp only [sum_sub_distrib,sum_add_distrib,loss,d1,d2,d3,d4,d5,d6,d7]
  rw [Fintype.card_fun,Fintype.card_fin,size]
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,size,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
  rfl
#print axioms linked
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
