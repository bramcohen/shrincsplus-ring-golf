import Uniform2754ChainActivePositive
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

theorem listBound (u b : ℕ) (c : Kind) :
    (choices u b c).length ≤ 32 ∧
    (choices u b c).all (fun r => decide ((r.shape.atom 1).copies ≤ 16)) = true := by
  have h : starts u b ≤ 4 := by unfold starts;split_ifs <;> decide
  unfold choices
  generalize starts u b = i at *
  split
  · decide +kernel
  interval_cases i <;> decide +kernel

theorem localBound {u b : ℕ} {c : Kind} {r : Paired.Choice} (m : r ∈ choices u b c)
    (sw sh : Bool) (d : Fin 4) : unitCost sw sh d c r ≤ 64 := by
  have p := of_decide_eq_true (List.all_eq_true.mp (listBound u b c).2 r m)
  have a : extra sw sh d c r.shape.first ≤ 4 := by
    cases c <;> simp only [extra] <;> (try split_ifs) <;> first | decide | (unfold spike;split_ifs <;> decide)
  rw [unitCost]
  split
  · omega
  exact (Nat.mul_le_mul (show (r.shape.atom 1).copies/2 ≤ 16 by omega) a)

theorem roleBound (r j : ℕ) : role r j ≤ 4 := by
  unfold role
  split <;> (try split_ifs) <;> decide

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

theorem pickBound (u b : ℕ) (s : H → Kind) (P : Finset H) :
    Fintype.card (Pick u b s P) ≤ 32^P.card := by
  unfold Pick
  rw [Fintype.card_pi]
  have e : 32^P.card = ∏ _ : ↥P, (32:ℕ) := by simp
  rw [e]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro j _
  exact (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans (listBound u b (s j.val)).1)

theorem massBound (k : Pick u b s P) (sw sh : Bool) (d : Fin 4) :
    mass k sw sh d ≤ 64^P.card := by
  have e : 64^P.card = ∏ _ : ↥P, (64:ℕ) := by simp
  rw [e]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ =>
    localBound (u:=u) (b:=b) (c:=s j.val) (r:=emit k j) (List.get_mem ..) sw sh d

theorem rankBound (k : Pick u b s P) (z : ↥P → Fin (Paths.radix b)) (j : ℕ) :
    rank (b:=b) (runs k) z j ≤ 2^23 := by
  have h := (bounded (b:=b) (runs k) z).trans (Paths.limits b).2
  cases j with
  | zero => rw [rank]; split <;> omega
  | succ j =>
    rw [rank]
    split
    · unfold bin
      split
      · omega
      exact (min_le_left ..).trans ((Nat.sub_le ..).trans (by omega))
    omega

def colCap (n : ℕ) := 2048^n*(64^n*2^23)

theorem colBound (k : Pick u b s P) (sw sh : Bool) (d : Fin 4) (j : ℕ) :
    columns k sw sh d j ≤ colCap P.card := by
  unfold columns colCap
  refine (sum_le_sum fun z _ => Nat.mul_le_mul (massBound k sw sh d) (rankBound k z j)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Paths.limits b).2 _)

theorem bits (n : ℕ) (h : n≤8) : 32^n*(colCap n*4) < 2^256 := by
  interval_cases n <;> decide +kernel

theorem combined (u b : ℕ) (s : H → Kind) (P : Finset H) (h : P.card ≤ 8)
    (f : Pick u b s P → ℕ) (hf : ∀ k, f k ≤ colCap P.card * 4) :
    (∑ k, f k) < 2^256 := by
  refine lt_of_le_of_lt (sum_le_sum (fun k _ => hf k)) ?_
  rw [sum_const,card_univ,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (pickBound u b s P)) (bits _ h)

theorem existsOrdinary (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool) (d : Fin 4)
    {n m : ℕ} (hn : centers s P=n) (hm : P.card=n+m) (hs : P.card ≤ 8) :
    ∃ M, Checked (n+m) n (grid u b s P sw sh d) M ∧ ∀ a c j, M a c j < 2^256 := by
  refine ⟨_,physical u b s P sw sh d hn hm,?_⟩
  intro a c j
  apply combined u b s P hs
  intro k
  have h := colBound k sw sh d j
  split <;> omega

theorem existsRole (u b : ℕ) (s : H → Kind) (P : Finset H) (x : ↥P) (r : ℕ)
    {n m : ℕ} (hn : centers s P=n) (hm : P.card=n+m) (hs : P.card ≤ 8) :
    ∃ M, Checked (n+m) n (roleGrid u b s P x (role r)) M ∧ ∀ a c j, M a c j < 2^256 := by
  refine ⟨_,weightedCheck u b s P x (role r) hn hm,?_⟩
  intro a c j
  apply combined u b s P hs
  intro k
  split
  · exact Nat.mul_le_mul (colBound k false false 0 j) (roleBound r _)
  exact Nat.zero_le _

#print axioms existsOrdinary
#print axioms existsRole
end
end Uniform2754.ChainActive
