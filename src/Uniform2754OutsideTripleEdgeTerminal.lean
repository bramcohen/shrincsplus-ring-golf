import Uniform2754OutsideTripleRepairPivot
import Alias29ContactsPhysical
import Alias29ContactsBits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Terminal
open Finset Contacts Batch PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000

private def bids (u v : PhysicalRanks.Key) :=
  (if PhysicalRanks.third v ≤ PhysicalRanks.third u then 1 else 0 : ℕ) + (if PhysicalRanks.second u = 13 ∧ PhysicalRanks.third v = 0 then 1 else 0)

private theorem arithmetic :
    PhysicalRanks.total (fun u => PhysicalRanks.weight u * PhysicalRanks.total (fun v => PhysicalRanks.weight v * bids u v)) = 34070 := by decide +kernel

theorem sumRanks (f : PhysicalRanks.Key → ℕ) :
    (∑ r : PhysicalRanks.Rank, f r.1) = PhysicalRanks.total (fun u => PhysicalRanks.weight u * f u) := by
  rw [Fintype.sum_sigma,←PhysicalRanks.sumTotal]
  simp

theorem rankCount : (∑ u : PhysicalRanks.Rank, ∑ v : PhysicalRanks.Rank, bids u.1 v.1) = 34070 := by
  have h (u : PhysicalRanks.Rank) := sumRanks (fun v => bids u.1 v)
  simp_rw [h]
  rw [sumRanks (fun u => PhysicalRanks.total (fun v => PhysicalRanks.weight v * bids u v))]
  exact arithmetic

variable {N : ℕ} {B : Bits N → PhysicalRanks.Rank → End} {base : ℕ}
private theorem leafCount (loc : ∀ i v, (B i v).leaf.val = Reentry.endpoint base N i)
    (u : Site) (v : PhysicalRanks.Rank) :
    (univ.filter (fun i => u = (B i v).leaf)).card ≤ ceiling (2^N) := by
  refine le_trans ?_ (fiberCap base N u.val)
  apply card_le_card
  intro i hi
  have eq := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,(loc i v).symm.trans (congrArg Fin.val eq.symm)⟩

theorem oneHelper (loc : ∀ i v, (B i v).leaf.val = Reentry.endpoint base N i)
    (rank : ∀ i v, (B i v).word = PhysicalRanks.word v.1)
    (A : PhysicalRanks.Rank → End) (hr : ∀ u, (A u).word = PhysicalRanks.word u.1) :
    (∑ u, ∑ v, ∑ i, if GuardT (A u) (B i v) then 1 else 0 : ℕ) ≤ 34070*(ceiling (2^N)) := by
  rw [←rankCount,sum_mul]
  apply sum_le_sum
  intro u _
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  let d := ceiling (2^N)
  have hit (s : Site) (P : Prop) [Decidable P] :
      (∑ i, if s=(B i v).leaf ∧ P then 1 else 0 : ℕ) ≤ (if P then 1 else 0) * d := by
    by_cases h : P
    · simp only [h,and_true,if_true,one_mul,←sum_filter,sum_const,smul_eq_mul,mul_one]
      exact leafCount loc s v
    simp [h]
  unfold bids
  rw [add_mul]
  apply le_trans _ (add_le_add (hit (A u).leaf (PhysicalRanks.third v.1 ≤ PhysicalRanks.third u.1))
    (hit (A u).sib (PhysicalRanks.second u.1=13 ∧ PhysicalRanks.third v.1=0)))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold GuardT
  simp only [rank,hr,PhysicalRanks.word]
  have union (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∨ Q)] :
      (if P ∨ Q then 1 else 0 : ℕ) ≤ (if P then 1 else 0)+(if Q then 1 else 0) := by
    by_cases p : P <;> by_cases q : Q <;> simp [p,q]
  exact union _ _

open Function

abbrev Bid := PhysicalRanks.Rank

def tariff (N : ℕ) : ℚ := 6814/13005 * ((ceiling (2^N) : ℕ):ℚ) / (2^N:ℕ)

theorem localMean (loc : ∀ i v, (B i v).leaf.val = Reentry.endpoint base N i)
    (rank : ∀ i v, (B i v).word = PhysicalRanks.word v.1)
    (A : Bid → End) (hr : ∀ u, (A u).word = PhysicalRanks.word u.1) :
    (∑ u, avg fun v => avg fun i => Masks.ind (GuardT (A u) (B i v))) ≤
      tariff N * ∑ _ : Bid,(1:ℚ) := by
  have h := oneHelper loc rank A hr
  have q : (∑ u, ∑ v, ∑ i, Masks.ind (GuardT (A u) (B i v))) ≤
      34070 * ((ceiling (2^N) : ℕ):ℚ) := by
    unfold Masks.ind
    exact_mod_cast h
  simp only [avg,←sum_div,bitCount,PhysicalRanks.cardRank,sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one]
  refine le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right q (Nat.cast_nonneg _)) (by norm_num : (0:ℚ) ≤ 255)) ?_
  unfold tariff
  exact le_of_eq (by ring)

/-- One necessary terminal condition, with arbitrary fixed helper paths.
The positions of the target's leaves are consecutive modulo 2049. -/
theorem suffix {H : Type} [Fintype H] [DecidableEq H]
    (loc : ∀ i v, (B i v).leaf.val = Reentry.endpoint base N i)
    (rank : ∀ i v, (B i v).word = PhysicalRanks.word v.1)
    (A : H → Bid → End) (hr : ∀ a u, (A a u).word = PhysicalRanks.word u.1) :
    (avg fun x : H → Bid => avg fun v => avg fun i =>
      Masks.ind (Guard (fun a => A a (x a)) (B i v))) ≤ Fintype.card H * tariff N := by
  let rate (a : H) (x : H → Bid) := avg fun v => avg fun i =>
    Masks.ind (GuardT (A a (x a)) (B i v))
  haveI : Nonempty Bid := Fintype.card_pos_iff.mp (by rw [PhysicalRanks.cardRank]; decide)
  have h (a : H) : avg (rate a) ≤ tariff N := by
    have s := Repair.pivot_bound (rate a) (fun _ => 1) a (tariff N) (by
      intro x; simp only [rate,update_self]; exact localMean loc rank (A a) (hr a))
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at s
    exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr s
  have join (x : H → Bid) (v : Bid) (i : Bits N) :
      Masks.ind (Guard (fun a => A a (x a)) (B i v)) ≤
        ∑ a,Masks.ind (GuardT (A a (x a)) (B i v)) := by
    have nn (a : H) (_ : a ∈ univ) : 0 ≤ Masks.ind (GuardT (A a (x a)) (B i v)) :=
      ite_nonneg zero_le_one le_rfl
    unfold Masks.ind
    split
    · rename_i g
      obtain ⟨a,p⟩ := g.2.1
      apply le_trans _ (single_le_sum nn (mem_univ a))
      unfold Masks.ind; rw [if_pos p]
    exact sum_nonneg nn
  refine le_trans (avgMono (fun x => avgMono fun v => avgMono fun i => join x v i)) ?_
  have collect {X : Type} [Fintype X] (f : X → H → ℚ) :
      (avg fun z => ∑ a, f z a) = ∑ a, avg fun z => f z a := by
    unfold avg
    rw [sum_comm,sum_div]
  simp_rw [collect]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun a _ => h a)

theorem rates : ∀ n : Fin 3, tariff (11+n.val) = 6814/13005/2048 := by decide +kernel

#print axioms suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Terminal
