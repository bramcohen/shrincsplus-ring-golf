import TraceExact
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

attribute [local irreducible] edge taps echo lowPos pos Rank.endpoint trace profile event wire
attribute [local instance] records
attribute [local irreducible] Track.token Track.source Track.describe
variable {x : Phys}

def starts (x : Phys) (v : Path) := v.1.val%16=x.1.val
def originSet {q : ℕ} (x : Phys) (B : Fin q → Path) := univ.filter fun j => starts x (B j)

theorem oneOrigin (x : Phys) :
    umean Path (fun v => if starts x v then 1 else 0) = 1/16 := by
  rw [←umean_equiv relabel,umean_prod]
  have m (p : Phys) (b : Fin 4) : starts x (variant p b) ↔ p.1=x.1 := by
    change (p.1.val+16*b.val)%16=x.1.val ↔ _
    rw [Fin.ext_iff]
    omega
  change umean Phys (fun p => umean (Fin 4) (fun b => if starts x (variant p b) then 1 else 0)) = _
  simp_rw [m,umean_const]
  unfold Phys
  let A := (r : Fin 14) → Terminal.L r.castSucc
  letI : Nonempty A := ⟨x.2⟩
  exact (umean_prod_fst (B:=A) (fun i : Fin 16 => if i=x.1 then 1 else 0)).trans
    (by simp [umean])

theorem otherOrigins (x : Phys) :
    umean Path (fun v => if ¬starts x v then 1 else 0) = 15/16 := by
  have e (v : Path) : (if starts x v then (1:ℚ) else 0) +
      (if ¬starts x v then (1:ℚ) else 0) = 1 := by split_ifs <;> norm_num
  have h := congrArg (umean Path) (funext e)
  rw [umean_add,oneOrigin,umean_const] at h
  linarith

variable {q : ℕ}
def startTerm (x : Phys) (S : Finset (Fin q)) (j : Fin q) (v : Path) : ℚ :=
  if j ∈ S then if starts x v then 1 else 0 else if ¬ starts x v then 1 else 0

theorem startProd (x : Phys) (S : Finset (Fin q)) (B : Fin q → Path) :
    (∏ j, startTerm x S j (B j)) = if originSet x B=S then 1 else 0 := by
  split
  · rename_i h
    subst S
    apply prod_eq_one
    intro i _
    by_cases a : starts x (B i) <;> simp [startTerm,originSet,a]
  · rename_i h
    have ne : ∃ j, ¬(j ∈ originSet x B ↔ j ∈ S) := by
      by_contra! eq
      exact h (Finset.ext eq)
    obtain ⟨j,hj⟩ := ne
    apply prod_eq_zero (mem_univ j)
    simp only [originSet,mem_filter,mem_univ,true_and] at hj
    unfold startTerm
    split_ifs <;> first | rfl | tauto

def binMass (q k : ℕ) := (1/16:ℚ)^k * (15/16:ℚ)^(q-k)
theorem subsetLaw (x : Phys) (S : Finset (Fin q)) :
    umean (Fin q → Path) (fun B => if originSet x B=S then 1 else 0) = binMass q S.card := by
  simp_rw [←startProd]
  rw [Rank.product (startTerm x S)]
  have h (j : Fin q) : umean Path (startTerm x S j) = if j ∈ S then 1/16 else 15/16 := by
    unfold startTerm
    by_cases e : j ∈ S
    · simp only [e,if_true]; exact oneOrigin x
    · simp only [e,if_false]; exact otherOrigins x
  simp_rw [h]
  rw [prod_ite]
  rw [show univ.filter (fun j : Fin q => j ∉ S) = Sᶜ by ext; simp]
  simp [binMass,card_compl,div_pow]

def startCount (q k : ℕ) : ℚ := q.choose k * binMass q k

theorem countLaw (x : Phys) (q : ℕ) (g : ℕ → ℚ) :
    umean (Fin q → Path) (fun B => g (originSet x B).card) =
      ∑ k ∈ range (q+1), startCount q k * g k := by
  have e (B : Fin q → Path) : g (originSet x B).card =
      ∑ S : Finset (Fin q), (if originSet x B=S then (1:ℚ) else 0)*g S.card := by
    simp [ite_mul]
  simp_rw [e]
  rw [umean_sum]
  simp_rw [umean_mul_right,subsetLaw]
  rw [←powerset_univ,sum_powerset_apply_card (fun k => binMass q k * g k)]
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,startCount,mul_assoc]
#print axioms countLaw
end
end Short2755.Primary.Trio.Track
