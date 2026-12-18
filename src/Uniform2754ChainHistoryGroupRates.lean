import Uniform2754ChainHistoryGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def rFee (u b : ℕ) := 4096*startRate u b
def wFee (single : Bool) : ℚ := if single then 1 else 2
def hFee (single : Bool) : ℚ := if single then 1 else 4

def charge (u b : ℕ) (sw sh : Bool) (s : Kind) : ℚ :=
  match s with
  | .free => rFee u b
  | .older => wFee sw
  | .fresh => hFee sh
  | _ => 1

def normalizedRate (sw sh : Bool) (t : Fin 4) (s : Kind) (j : ℕ) : ℚ :=
  match s with
  | .center => 1
  | .one | .two => 0
  | .free => 1/4096
  | .older => if sw ∧ j=0 then 2/4096 else 1/4096
  | .fresh => if sh then (spike t j:ℚ)/4096 else 1/4096

def localCost (sw sh : Bool) (t : Fin 4) (s : Kind) (r : Paired.Choice) :=
  if r.shape = .dark then (1:ℚ) else normalizedRate sw sh t s r.shape.first * (r.shape.atom 1).copies / 16

theorem chargePos (u b : ℕ) (sw sh : Bool) (s : Kind) :
    0 ≤ charge u b sw sh s := by
  cases s <;> simp only [charge,rFee,startRate,wFee,hFee] <;> try split
  all_goals positivity

theorem tariffPos (u b : ℕ) (t : Fin 4) (s : Kind) (r : Paired.Choice) :
    0 ≤ tariff u b t s r := by
  cases s <;> simp only [tariff,Paired.ChainHistory.envelope,startRate] <;> split_ifs <;> positivity

theorem localBound (u b : ℕ) (sw sh : Bool) (t : Fin 4) (s : Kind) (r : Paired.Choice) :
    tariff u b t s r ≤ (if r.shape=.dark then 1 else charge u b sw sh s) * localCost sw sh t s r := by
  unfold tariff localCost
  split
  · norm_num
  rw [←mul_div_assoc,←mul_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have m : (spike t r.shape.first : ℚ) ≤ 4 := by unfold spike;split_ifs <;> norm_num
  cases s <;> simp only [normalizedRate,charge,Paired.ChainHistory.envelope,wFee,hFee,rFee] <;> (try split_ifs) <;>
    first | linarith | simp_all

variable {H : Type} [Fintype H] [DecidableEq H]
theorem productCharge (u b : ℕ) (sw sh : Bool) (s : H → Kind) (r : H → Paired.Choice) :
    (∏ j, if (r j).shape=.dark then 1 else charge u b sw sh (s j)) =
      rFee u b ^ (active s .free r).card * wFee sw ^ (active s .older r).card *
      hFee sh ^ (active s .fresh r).card := by
  have eq (c : Kind) (d : ℚ) :
      d ^ (active s c r).card =
        ∏ j, if s j = c ∧ (r j).shape ≠ .dark then d else 1 := by
    rw [active,pool,filter_filter,←prod_filter,prod_const]
  rw [eq,eq,eq,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  cases s j <;> by_cases h : (r j).shape=.dark <;> simp [h,charge]

def spikeW (a q l : ℕ) := decide (a=0 ∧ q=1 ∧ l=0)
def spikeH (l : ℕ) := decide (l=1)
def scalar (u b a q l : ℕ) :=
  rFee u b ^ a * wFee (spikeW a q l) ^ q * hFee (spikeH l) ^ l

theorem scalarPos (u b a q l : ℕ) : 0 ≤ scalar u b a q l := by
  unfold scalar rFee startRate wFee hFee
  split_ifs <;> positivity

def subtotal (u b : ℕ) (s : H → Kind) (t : H → Fin 4) (G : Table H) (i : ℕ)
    (A W L : Finset H) :=
  ∑ k ∈ sector u b s A W L,
    (∏ j, localCost (spikeW A.card W.card L.card) (spikeH L.card) (t j) (s j) (route k j)) *
      weight b i s G (route k)

theorem scaleBill (u b : ℕ) (s : H → Kind) (t : H → Fin 4) (G : Table H)
    (nz : ∀ s j, 0 ≤ G s j) (i : ℕ) (A W L : Finset H) :
    bill u b s t G i A W L ≤ scalar u b A.card W.card L.card * subtotal u b s t G i A W L := by
  unfold bill subtotal
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  obtain ⟨e,f,g⟩ := (mem_filter.mp hk).2
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · have p := prod_le_prod (s:=univ) (fun j _ => tariffPos u b (t j) (s j) (route k j))
      (fun j _ => localBound u b (spikeW A.card W.card L.card) (spikeH L.card) (t j) (s j) (route k j))
    rw [prod_mul_distrib,productCharge,e,f,g] at p
    exact p
  unfold weight
  exact div_nonneg (sum_nonneg fun z _ => rowPos _ _ _ _ (nz _)) (by positivity)

#print axioms scaleBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
