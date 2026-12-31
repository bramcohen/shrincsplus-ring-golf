import Alias29ExternalAllowance
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 270000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open Distinct
open ShrincsGolfCandidate.CodeW
def amount (f : Fin 3 → Ticket → Prop) (k : Fin 3) :=
  Load.unitCap k * umean Ticket (fun x => if f k x then (1:ℚ) else 0)
def regular (k : Fin 3) (n : ℕ) (H : Bucket n) := amount (fun b => Event.regular b H) k
def header (k : Fin 3) (n : ℕ) (H : Bucket n) := amount (fun b => Event.header b H) k
theorem header_nn (k : Fin 3) (n : ℕ) (H : Bucket n) : 0 ≤ header k n H :=
  mul_nonneg (Load.capPos k) (umean_nonneg (fun _ => ite_nonneg zero_le_one le_rfl))
private theorem orInd (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] (h : a → b ∨ c) :
    (if a then 1 else 0 : ℚ) ≤ (if b then 1 else 0) + (if c then 1 else 0) := by
  split_ifs <;> norm_num <;> tauto
theorem partition (k : Fin 3) (n : ℕ) (H : Bucket n) :
    Load.unitCap k * share k H ≤ regular k n H + header k n H := by
  unfold regular header amount share
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  unfold umean
  rw [←add_div,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  exact orInd _ _ _ (Event.separate k H x)

theorem odds_hi (u : Key) : odds u.m ≤ Alt131.acc := by
  have h := u.m.limits.2
  unfold Census.Mask.weight at h
  have l := (div_le_iff₀ (by norm_num : (0:ℚ)<29)).mp h
  unfold odds
  simp only [Ticket,_root_.Alias29.Digest.Route,Ranks,Fintype.card_prod,Fintype.card_fin]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right l (by positivity : (0:ℚ) ≤ copies)) (by positivity)) (by positivity)) ?_
  decide +kernel
private theorem le_rate (k : Fin 3) (x y : ℚ) (e : x = Reweighted.rate y k) (h : Zm ≤ y) :
    x ≤ Reweighted.rate Zm k :=
  e.le.trans (div_le_div_of_nonneg_left (Reweighted.slotPos k) (by decide +kernel) h)
theorem pay_cap (u : Key) (j : Place) (h : j ∈ u.m.allowed) :
    2^127 * odds u.m * u.m.law.wt j ≤ Load.unitCap (Census.tier j) := by
  have e : u.m.law.wt j ≤ Reweighted.rate Zm (Census.tier j) :=
    le_rate _ _ _ (Census.Mask.exactRate u.m j h) u.m.limits.1
  have b : 2^127 * odds u.m ≤ Load.scale :=
    (mul_le_mul_of_nonneg_left (odds_hi u) (by positivity : (0:ℚ) ≤ 2^127)).trans_eq (mul_comm _ _)
  exact mul_le_mul b e (u.m.law.pos j) (by decide +kernel : 0 ≤ Load.scale)

abbrev Fee := Fin 3 → (n : ℕ) → Bucket n → ℚ
def one (u : Key) (f : Fee) (j : Place) (c : Place → ℕ) (H : Body c) :=
  if j ∈ u.m.allowed then f (Census.tier j) (c j) (H j) else 0
def feeAt (u : Key) (f : Fee) (j : Place) (xs : List Answer) :=
  collect (one u f j) xs (fun _ => 0) default

theorem local_le (u : Key) (x y : Fee)
    (h : ∀ k n H, regular k n H ≤ x k n H+y k n H)
    (j : Place) (xs : List Answer) :
    2^127*score u xs j ≤ feeAt u x j xs + feeAt u y j xs + feeAt u header j xs := by
  rw [price_batch]
  unfold feeAt
  suffices h1 : ∀ c (H : Body c), 2^127*collect (fun _ b => odds u.m*u.m.law.wt j*share (Census.tier j) (b j)) xs c H ≤
      collect (one u x j) xs c H + collect (one u y j) xs c H + collect (one u header j) xs c H from h1 _ _
  intro c H
  induction xs generalizing c with
  | nil =>
    simp only [collect,one]
    split
    next hj =>
      rw [←mul_assoc,←mul_assoc]
      exact (mul_le_mul_of_nonneg_right (pay_cap _ _ hj) (share_nn _ _)).trans
        ((partition _ _ _).trans (add_le_add_left (h _ _ _) _))
    next hj => rw [dead u j hj];ring_nf;exact le_rfl
  | cons _ _ ih => simp only [collect];exact ih _ _
#print axioms local_le
end
end Short2755.Primary.RootGame.Alias29.External

-- rss41004
