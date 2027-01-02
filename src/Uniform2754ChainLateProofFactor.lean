import Uniform2754ChainLateProofLocalCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths PhysicalRanks

theorem meanFirst {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℚ) :
    avg (fun ab : A × B => f ab.1) = avg f := by
  rw [avgProd]
  simp only [avgConst]

theorem coreMean (k : Fin 3) (f : Core k → (Fin n → Core k) → ℚ) :
    avg (fun x => avg (fun y : Bucket n => f (draw k x).1 (fun l => (draw k (y l)).1))) =
      avg (fun z => avg (f z)) := by
  let : ∀ b : Fin 11, Nonempty (Fin (Paths.radix b.val)) :=
    fun b => ⟨⟨0,(Paths.limits b.val).1⟩⟩
  let : Nonempty (Event.Other k) := ⟨(draw k (Classical.arbitrary Ticket)).2.2.2⟩
  let : Nonempty Column := ⟨(draw k (Classical.arbitrary Ticket)).2.2.1⟩
  have inner (z : Core k) :
      avg (fun y : Bucket n => f z (fun l => (draw k (y l)).1)) = avg (f z) := by
    change avg (fun y : Bucket n => f z (drawAll k (Fin n) y).1) = _
    rw [avgCongr (drawAll k (Fin n))]
    simp only [Equiv.apply_symm_apply]
    exact meanFirst _
  simp_rw [inner]
  rw [avgCongr (draw k)]
  simp only [Equiv.apply_symm_apply]
  exact meanFirst (fun z => avg (f z))

theorem projectedCoreBound (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (F : Core k → (Fin n → Core k) → ℚ)
    (bound : ∀ x y, ∑ r ∈ freeEnds k x y j p, freeCost k x y j p r ≤
      F (draw k x).1 (fun l => (draw k (y l)).1)) :
    census k hn hj p ≤ Load.unitCap k * avg (fun z => avg (F z)) := by
  refine le_trans (localCensus k hn hj p) ?_
  rw [←coreMean k F]
  exact mul_le_mul_of_nonneg_left (avgMono fun x => avgMono fun y => bound x y) (Load.capPos _)
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

theorem productMean {A : Type} [Fintype A] (f : Fin n → A → ℚ) :
    avg (fun y : Fin n → A => ∏ i, f i (y i)) = ∏ i, avg (f i) := by
  unfold avg
  rw [prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

variable {D : Type}

def weightedRows (S : Finset D) (w : D → ℚ) (f : D → Fin n → Core k → ℚ)
    (y : Fin n → Core k) :=
  ∑ d ∈ S, w d * ∏ i, f d i (y i)

theorem weightedMean (S : Finset D) (w : D → ℚ) (f : D → Fin n → Core k → ℚ) :
    avg (weightedRows S w f) = ∑ d ∈ S, w d * ∏ i, avg (f d i) := by
  have swap : avg (weightedRows S w f) =
      ∑ d ∈ S, avg (fun y : Fin n → Core k => w d * ∏ i, f d i (y i)) := by
    unfold avg weightedRows
    rw [sum_comm,sum_div]
  rw [swap]
  apply sum_congr rfl
  intro d _
  rw [avgTimes,productMean]

theorem factorCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (S : Core k → Finset D) (w : Core k → D → ℚ)
    (f : Core k → D → Fin n → Core k → ℚ)
    (cover : ∀ x y, ∑ r ∈ freeEnds k x y j p, freeCost k x y j p r ≤
      weightedRows (S (draw k x).1) (w (draw k x).1) (f (draw k x).1)
        (fun l => (draw k (y l)).1)) :
    census k hn hj p ≤ Load.unitCap k *
      avg (fun z => ∑ d ∈ S z, w z d * ∏ i, avg (f z d i)) := by
  have z := projectedCoreBound k hn hj p (fun a => weightedRows (S a) (w a) (f a)) cover
  simp_rw [weightedMean] at z
  exact z

theorem histogramMean {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (g : Fin n → B) (f : B → A → ℚ) :
    avg (fun y : Fin n → A => ∏ i, f (g i) (y i)) =
      ∏ v, avg (f v) ^ (univ.filter (fun i => g i = v)).card := by
  rw [productMean (fun i => f (g i))]
  rw [← prod_fiberwise_of_maps_to (fun i _ => mem_univ (g i)) (fun i => avg (f (g i)))]
  apply prod_congr rfl
  intro v _
  rw [← prod_const]
  apply prod_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

variable {B : Type} [Fintype B] [DecidableEq B]

def wordMultiplicity (k : Fin 3) (x : Ticket) (j : ℕ) (code : Ticket → ℕ → B)
    (v : B) (y : Ticket) : ℚ :=
  ((choicesAt k x y j).filter (fun r => code y r = v)).card

theorem oneWord (k : Fin 3) (x : Ticket) (j : ℕ) (code : Ticket → ℕ → B)
    (y : Bucket n) (P : (Fin n → B) → ℚ) :
    (∑ r ∈ Fintype.piFinset (fun i => choicesAt k x (y i) j),
      P (fun i => code (y i) (r i))) =
    ∑ g : Fin n → B, P g * ∏ i, wordMultiplicity k x j code (g i) (y i) := by
  let T := Fintype.piFinset (fun i => choicesAt k x (y i) j)
  let f := fun (r : Fin n → ℕ) (i : Fin n) => code (y i) (r i)
  have maps (r) (_ : r ∈ T) : f r ∈ univ := mem_univ _
  rw [← sum_fiberwise_of_maps_to maps (fun r => P (f r))]
  apply sum_congr rfl
  intro g _
  let U := fun i => (choicesAt k x (y i) j).filter (fun r => code (y i) r = g i)
  have eq : T.filter (fun r => f r = g) = Fintype.piFinset U := by
    ext r
    simp only [T,U,f,mem_filter,Fintype.mem_piFinset,funext_iff,forall_and]
  calc
    _ = ∑ _r ∈ T.filter (fun r => f r = g), P g := by
      apply sum_congr rfl
      intro r m
      exact congrArg P (mem_filter.mp m).2
    _ = _ := by
      rw [eq,sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod,mul_comm]
      rfl

theorem wordAverage (k : Fin 3) (x : Ticket) (j : ℕ) (code : Ticket → ℕ → B)
    (P : (Fin n → B) → ℚ) :
    avg (fun y : Bucket n => ∑ r ∈ Fintype.piFinset (fun i => choicesAt k x (y i) j),
      P (fun i => code (y i) (r i))) =
    ∑ g : Fin n → B, P g * ∏ v, avg (wordMultiplicity k x j code v) ^
      (univ.filter (fun i => g i = v)).card := by
  simp_rw [oneWord k x j code _ P]
  rw [avgSeries (fun (y : Bucket n) (g : Fin n → B) => P g * ∏ i, wordMultiplicity k x j code (g i) (y i))]
  apply sum_congr rfl
  intro g _
  rw [avgTimes,histogramMean g (wordMultiplicity k x j code)]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
