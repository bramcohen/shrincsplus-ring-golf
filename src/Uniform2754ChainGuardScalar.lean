import Uniform2754SmallFinish
namespace Uniform2754.ChainGuard
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Saturate
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
section
section
-- Fold right, so H is applied first, W second, free last.
def schedule (l w h : ℕ) := List.replicate l 6 ++ (List.replicate w 12 ++ List.replicate h 48)

def numerator (k l w h : ℕ) (sq : Bool) :=
  (batch (fun i => cellNum k i sq) (schedule l w h)).a

def value (k l w h : ℕ) (sq : Bool) :=
  (numerator k l w h sq : ℚ)/(denom * 2048^(l+(w+h)))

theorem runEq (k l w h : ℕ) (sq : Bool) :
    run (fun i => cell k i sq) ((schedule l w h).map prob) 0 = value k l w h sq := by
  have v : ∀ L : List ℚ, ∀ i, run (fun r => cell k r sq) L i =
      run (fun r => (cellNum k r sq:ℚ)/denom) L i := by
    intro L
    induction L with
    | nil => exact fun i => (simpleEq ..).trans (reduced k _ sq (min_le_left _ _))
    | cons x L ih => intro i; rw [run,run,ih,ih]
  rw [v,exactNat _ _ (by decide),value,numerator]
  · have e := agrees (fun r => cellNum k r sq) (schedule l w h) 0 (by decide)
    rw [←e,show (schedule l w h).length = l+(w+h) by simp [schedule]]
    rfl
  intro p hp
  simp [schedule,List.mem_replicate] at hp
  omega

variable {H : Type} [Fintype H] [DecidableEq H]

def rate (c : Kind) : ℚ := 6 * tightEdge c / 2048

def qty (s : H → Kind) (S : Finset H) (c : Kind) := (S.filter fun j => s j = c).card

def idle (s : H → Kind) (S : Finset H) :=
  qty s S .center + qty s S .one + qty s S .two

omit [Fintype H] in
theorem schedulePerm (s : H → Kind) (S : Finset H) :
    (S.toList.map fun j => rate (s j)).Perm
      (List.replicate (idle s S) 0 ++ (schedule (qty s S .free) (qty s S .older)
        (qty s S .fresh)).map prob) := by
  induction S using Finset.induction_on with
  | empty => simp [qty,idle,schedule]
  | @insert j S hj ih =>
    have prep : ((insert j S).toList.map fun i => rate (s i)).Perm
        (rate (s j) :: (S.toList.map fun i => rate (s i))) :=
      List.Perm.map (fun i => rate (s i)) (toList_insert hj)
    apply prep.trans
    apply (List.Perm.cons _ ih).trans
    have ins (c) : qty s (insert j S) c = qty s S c + if s j = c then 1 else 0 := by
      unfold qty
      rw [filter_insert]
      split <;> simp [hj]
    have step (x : ℚ) (a b : List ℚ) : (x :: (a ++ b)).Perm (a ++ x::b) :=
      List.perm_middle.symm
    have ii : idle s (insert j S) = idle s S + if tightEdge (s j) = 0 then 1 else 0 := by
      cases e : s j <;> simp [idle,ins,e,tightEdge] <;> omega
    cases e : s j <;> simp [ii,ins,e,schedule,List.replicate_succ,rate,tightEdge,prob] <;> try norm_num
    all_goals first
      | exact step ..
      | exact (step ..).trans (List.Perm.append_left _ (step ..))
      | exact (step ..).trans (List.Perm.append_left _ ((step ..).trans (List.Perm.append_left _ (step ..))))

theorem runPrice (s : H → Kind) (sq : Bool) :
    run (fun i => cell (population s .center) i sq)
      (univ.toList.map fun j => rate (s j)) 0 =
      value (population s .center) (population s .free)
        (population s .older) (population s .fresh) sq := by
  rw [perm _ (schedulePerm s univ),Saturate.quiet,runEq]
  rfl

theorem exactPrice (g : H → Paired.Status) (sq : Bool) :
    tightPrice g sq = value (ChainBins.count g) (cohort g .free).card
      (cohort g .older).card (cohort g .fresh).card sq :=
  runPrice (fun j => kind 11 (g j)) sq

#print axioms exactPrice
end

theorem inc (k : ℕ) (sq : Bool) (i : ℕ) (hi : i < 4) :
    cell k i sq ≤ cell k (i+1) sq := by
  rw [simpleEq,simpleEq,reduced k i sq (by omega),reduced k (i+1) sq (by omega)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  by_cases h : 4 ≤ k
  · simp [cellNum,h]
  interval_cases k <;> interval_cases i <;> cases sq <;> decide

theorem valid (c : Kind) : 0 ≤ rate c ∧ rate c ≤ 1 := by
  cases c <;> norm_num [rate,tightEdge]

theorem rises (k : ℕ) (sq : Bool) (L : List Kind) (i : ℕ) (hi : i ≤ 4) :
    run (fun r => cell k r sq) (L.map rate) i ≤
      run (fun r => cell k r sq) (L.map rate) (min 4 (i+1)) := by
  induction L generalizing i with
  | nil =>
    simp only [List.map_nil,run,min_eq_right hi]
    by_cases h : i=4
    · subst i;exact le_rfl
    simp only [min_eq_right (show i+1 ≤ 4 by omega)]
    exact inc k sq i (by omega)
  | cons c L ih =>
    rw [List.map_cons,run,run]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih i hi) (sub_nonneg.mpr (valid c).2))
      (mul_le_mul_of_nonneg_left (ih _ (min_le_left _ _)) (valid c).1)

def premium : Kind → Kind
  | .center => .center
  | .older | .fresh => .fresh
  | _ => .free

theorem raise (k : ℕ) (sq : Bool) (L : List Kind) (i : ℕ) (hi : i ≤ 4) :
    run (fun r => cell k r sq) (L.map rate) i ≤
      run (fun r => cell k r sq) ((L.map premium).map rate) i := by
  induction L generalizing i with
  | nil => exact le_rfl
  | cons c L ih =>
    have up : rate c ≤ rate (premium c) := by cases c <;> norm_num [rate,premium,tightEdge]
    simp only [List.map_cons]
    rw [run,run]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih i hi) (sub_nonneg.mpr (valid c).2))
      (mul_le_mul_of_nonneg_left (ih _ (min_le_left _ _)) (valid c).1)) ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr (rises k sq (L.map premium) i hi))]

variable {H : Type} [Fintype H] [DecidableEq H]

theorem premiumCounts (s : H → Kind) :
    population (premium ∘ s) .center = population s .center ∧
    population (premium ∘ s) .fresh = population s .fresh + population s .older ∧
    population (premium ∘ s) .older = 0 ∧
    population (premium ∘ s) .free + population s .center +
      (population s .fresh + population s .older) = Fintype.card H := by
  have total : (∑ _ : H, (1:ℕ)) = Fintype.card H := by simp
  refine ⟨?_,?_,?_,?_⟩
  all_goals simp only [population,card_filter,←sum_add_distrib]
  · have h (c : Kind) : (if premium c=.center then 1 else (0:ℕ)) =
        if c=.center then 1 else 0 := by cases c <;> decide
    exact sum_congr rfl fun j _ => h (s j)
  · have h (c : Kind) : (if premium c=.fresh then 1 else (0:ℕ)) =
        (if c=.fresh then 1 else 0) + (if c=.older then 1 else 0) := by cases c <;> decide
    exact sum_congr rfl fun j _ => h (s j)
  · have h (c : Kind) : (if premium c=.older then 1 else (0:ℕ)) = 0 := by cases c <;> decide
    exact sum_eq_zero fun j _ => h (s j)
  · have h (c : Kind) : (if premium c=.free then 1 else (0:ℕ)) +
        (if c=.center then 1 else 0) + ((if c=.fresh then 1 else 0) + (if c=.older then 1 else 0)) =
        1 := by cases c <;> decide
    rw [←total]
    exact sum_congr rfl fun j _ => h (s j)

theorem padded (g : H → Paired.Status) (sq : Bool) :
    tightPrice g sq ≤ value (ChainBins.count g)
      (Fintype.card H - ChainBins.count g - ((cohort g .fresh).card + (cohort g .older).card))
      0 ((cohort g .fresh).card + (cohort g .older).card) sq := by
  let s := fun j => kind 11 (g j)
  obtain ⟨hk,hz,hw,hq⟩ := premiumCounts s
  have f : population (premium ∘ s) .free = Fintype.card H - population s .center -
      (population s .fresh + population s .older) := by omega
  have y := raise (population s .center) sq (univ.toList.map s) 0 (by decide)
  simp only [List.map_map,Function.comp_def] at y
  refine y.trans_eq ?_
  have p := runPrice (premium ∘ s) sq
  rw [hk,hz,hw,f] at p
  exact p

#print axioms padded
end

def U : ℕ := 2^244
def d : ℚ := 111/100

def ceilDiv (a b : ℕ) := (a+b-1)/b

theorem ceilOK (a b : ℕ) (h : 0 < b) : a ≤ ceilDiv a b * b := by
  have e := Nat.div_add_mod (a+b-1) b
  have f := Nat.mod_lt (a+b-1) h
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

def term (k n j : ℕ) :=
  ceilDiv (numerator k (n-j) 0 j false * U * 100^j) (denom * 2048^n * 111^j)

def raw (k n : ℕ) : ℕ := (range (n+1)).sup (term k n)
def scalar (k n : ℕ) : ℚ := (raw k n:ℚ)/U

theorem termIneq (k n j z : ℕ) (hj : j ≤ n) (hz : term k n j ≤ z) :
    value k (n-j) 0 j false ≤ (z:ℚ)/U * d^j := by
  have h : 0 < denom := by decide
  have u : 0 < U := by decide
  have a := (ceilOK _ _ (show 0 < denom * 2048^n * 111^j by positivity)).trans
    (Nat.mul_le_mul_right _ (show ceilDiv (numerator k (n-j) 0 j false * U * 100^j) _ ≤ z from hz))
  have c : (numerator k (n-j) 0 j false:ℚ) * U * 100^j ≤ z*(denom*2048^n*(111:ℚ)^j) := by
    exact_mod_cast a
  unfold value d
  rw [show n-j+(0+j) = n by omega,div_pow]
  field_simp
  linarith only [c]

theorem scalarIneq (k n j : ℕ) (hj : j ≤ n) :
    value k (n-j) 0 j false ≤ scalar k n * d^j :=
  termIneq _ _ _ _ hj (Finset.le_sup (f:=term k n) (mem_range.mpr (Nat.lt_succ_of_le hj)))

variable {H : Type} [Fintype H] [DecidableEq H]
theorem last (g : H → Paired.Status) :
    tightPrice g false ≤ scalar (ChainBins.count g) (Fintype.card H - ChainBins.count g) *
      d^((cohort g .fresh).card + (cohort g .older).card) := by
  let s := fun j => kind 11 (g j)
  have e := (premiumCounts s).2.2.2
  have j : population s .fresh + population s .older ≤ Fintype.card H - population s .center := by omega
  exact (padded g false).trans (scalarIneq _ _ _ j)

theorem lastTable {T : ℕ → ℕ → ℚ}
    (upper : ∀ k ≤ Fintype.card H, scalar k (Fintype.card H-k) ≤ T 11 k)
    (g : H → Paired.Status) :
    tightPrice g false ≤ T 11 (ChainBins.count g) *
      d^((cohort g .fresh).card + (cohort g .older).card) := by
  refine (last g).trans (mul_le_mul_of_nonneg_right (upper _ (card_le_univ _)) ?_)
  unfold d;positivity

#print axioms last
end
end Uniform2754.ChainGuard
