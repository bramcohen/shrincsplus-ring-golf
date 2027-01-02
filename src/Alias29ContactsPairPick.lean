import Alias29ContactsPairReach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
section
section
variable {b u : ℕ} {s : Status}

def tariff (u b i age tag : ℕ) : ℚ :=
  if age = 0 then 1 else if age = 4 then startRate u b else enter age i tag / (4096:ℚ)

theorem oldEnough (w : Width u) (t : b<11) (d : 3≤b) : (1:ℚ)/4096 ≤ startRate u b := by
  obtain ⟨p,h,_⟩ := of_decide_eq_true (startCertified w ⟨b,t⟩)
  have y : (0:ℚ)<↑(den u b) := by exact_mod_cast p
  rw [startRate,div_le_div_iff₀ (by norm_num) y,one_mul]
  exact_mod_cast h d

theorem tariffRate (w : Width u) (t : b<11) (h : Legal b s) (i : ℕ) :
    s.rate u b i ≤ tariff u b i (ageAt b s) (badge s) := by
  cases s with
  | centered => simp [Status.rate,ageAt,tariff]
  | pending => simp [Status.rate,ageAt,tariff]
  | released a j r d =>
    have l := h.1
    by_cases q : 4≤b-a
    · rw [Status.rate,ageAt,min_eq_left q,tariff,if_neg (by decide),if_pos rfl,
        enter,if_neg (by omega),if_neg (by omega),if_neg (by omega),Nat.cast_one]
      exact oldEnough w t (by omega)
    rw [Status.rate,ageAt,min_eq_right (by omega),tariff,if_neg (by omega),if_neg (by omega),badge]

theorem terminalPair (h : Legal 11 s) :
    s.pairRate = (if ageAt 11 s=0 then 0 else enter (ageAt 11 s) 0 (badge s) / (2048:ℚ)) := by
  cases s with
  | centered => rfl
  | pending => norm_num [Status.pairRate,ageAt,enter]
  | released a i r d =>
    have l := h.1
    rw [Status.pairRate,ageAt,if_neg (by omega),badge]
    by_cases q : 4≤11-a
    · rw [min_eq_left q,enter,if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    rw [min_eq_right (by omega)]

theorem terminalGuard (h : Legal 11 s) :
    s.guardRate = guard (ageAt 11 s) (badge s) / (2048:ℚ) := by
  cases s with
  | centered => norm_num [Status.guardRate,guard,ageAt]
  | pending => norm_num [Status.guardRate,guard,ageAt]
  | released a i r d =>
    rw [Status.guardRate,ageAt,badge]
    by_cases q : 4≤11-a
    · rw [min_eq_left q,guard,if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    rw [min_eq_right (by omega)]

#print axioms tariffRate
#print axioms terminalPair
#print axioms terminalGuard
end

variable {H : Type} [Fintype H] [DecidableEq H]
abbrev Pick (H : Type) := H → Option Bool
def band (g : Status) (r : Choice) : Option Bool :=
  if g.live ∨ r.shape=.dark then none else some (decide (2 ≤ r.shape.first))
def pickBand (g : H → Status) (r : H → Choice) : Pick H := fun j => band (g j) (r j)
def sideRate (g : Status) (u b : ℕ) : Option Bool → ℚ
  | none => 1
  | some d => if g.live then 0 else g.rate u b (if d then 2 else 0)
def basePrice (r : Choice) (t : Bool) : ℚ :=
  if r.shape=.dark then 1 else ((r.shape.atom 1).copies:ℚ) / 16 * prepaid r.radius t

theorem chooseBand (g : Status) (u b : ℕ) (t : Bool) (r : Choice) :
    cost g u b t r = sideRate g u b (band g r) * basePrice r t := by
  by_cases d : r.shape=.dark
  · simp [cost,basePrice,d,band,sideRate]
  by_cases v : g.live=true
  · cases g <;> simp [Status.live] at v
    simp [cost,basePrice,d,band,sideRate,Status.rate,Status.live]
  have e : g.rate u b (if decide (2≤r.shape.first) then 2 else 0)=g.rate u b r.shape.first := by
    cases g with
    | released a i n m =>
      by_cases y : 2≤r.shape.first
      · simp [Status.rate,enter,y,not_lt.mpr y]
      simp [Status.rate,enter,y,not_le.mp y]
    | _ => rfl
  simp only [cost,d,basePrice,band,v,Bool.false_eq_true,false_or,if_false,sideRate,e]
  ring

theorem rateNonneg (g : Status) (u b : ℕ) (d : Option Bool) : 0 ≤ sideRate g u b d := by
  cases d with
  | none => exact zero_le_one
  | some x => rw [sideRate];split;exact le_rfl;exact g.ratePos ..

def weight (g : H → Status) (u b : ℕ) (p : Pick H) := ∏ j, sideRate (g j) u b (p j)
def load (p : Pick H) (d : Bool) := (univ.filter fun j => p j=some d).card

variable {R : Type} [CommSemiring R] (ι : ℚ →+* R) (E L : R)
def token (d : Option Bool) : R :=
  (if d=some false then E else 1) * (if d=some true then L else 1)

theorem powers (p : Pick H) :
    (∏ j,token E L (p j)) = E^load p false * L^load p true := by
  unfold token load
  rw [prod_mul_distrib,←prod_filter,←prod_filter,prod_const,prod_const]

theorem polynomial (g : H → Status) (u b : ℕ) :
    (∑ p : Pick H, ι (weight g u b p) * (E^load p false * L^load p true)) =
      ∏ j, (1 + ι (sideRate (g j) u b (some false)) * E +
        ι (sideRate (g j) u b (some true)) * L) := by
  simp_rw [←powers E L,weight,map_prod,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun j d => ι (sideRate (g j) u b d) * token E L d)]
  apply prod_congr rfl
  intro j _
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp [token,sideRate]
  ring
#print axioms chooseBand
#print axioms polynomial
end

variable {H : Type} [Fintype H] [DecidableEq H]
  (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool)
  (m : Mask) (V : (H → Choice) → (H → Fin (radix b)) → ℚ)

def base (p : Pick H) :=
  ∑ a : Labeling m H, ∑ i : Choices g u b f (role a), ∑ z,
    let r := picked i
    if p=pickBand g r then (∏ j, basePrice (r j) (defer r j)) * V r z else 0

theorem factor (r : H → Choice) (z : H → Fin (radix b)) :
    (∏ j, cost (g j) u b (defer r j) (r j)) * V r z =
      ∑ p, weight g u b p * (if p=pickBand g r then
        (∏ j, basePrice (r j) (defer r j)) * V r z else 0) := by
  simp only [chooseBand,prod_mul_distrib,weight,pickBand,←mul_assoc,mul_ite,mul_zero,sum_ite_eq',
    sum_ite_eq,mem_univ,if_true]

theorem selection :
    jointSum g u b f m defer V = ∑ p, weight g u b p * base g u b f m V p := by
  unfold jointSum base
  simp only [factor g u b V,mul_sum]
  conv_lhs =>
    arg 2;ext a
    arg 2;ext i
    rw [sum_comm]
  conv_lhs =>
    arg 2;ext a
    rw [sum_comm]
  rw [sum_comm]

def panel (x : Bits 4) (F : Local H) (i j : Bool) (p : Pick H) :=
  ∑ d : Mask, base g u b (stencil b x) (needMask i d)
    (quoteWord b d (F (pending d) (paid j d)) g defer) p / (radix b:ℚ)^Fintype.card H

theorem activeMean (F : Local H) (i j : Bool) :
    avg (fun x => linear u b x defer F i j g) =
      ∑ p, weight g u b p * avg (fun x => panel g u b x F i j p) := by
  unfold panel linear advanceFee
  simp_rw [selection,sum_div,mul_div_assoc,avgSeries,avgTimes]
  rw [sum_comm];simp_rw [mul_sum]
#print axioms activeMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
