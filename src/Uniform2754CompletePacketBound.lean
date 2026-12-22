import Uniform2754CompleteSlotProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

abbrev ResultFee := Sizes → ℕ → ℚ

def queued (E : ResultFee) (xs : Sizes) : ResultFee := fun ys c => E (xs ++ ys) c

def packetPrice (s : ℕ) (a : Fin 4) (g : ℕ) (v : PacketCode) :=
  ticketCost s a g (v.1.map fun k => ((),k)) *
    charge (fun F => packetFee s a F v.1) v.2.1

def ticketFactor (s : ℕ) (a : Fin 4) (k g : ℕ) := min 1 ((capacity s a k : ℚ) / g)

theorem ticketFactor_nn (s : ℕ) (a : Fin 4) (k g : ℕ) :
    0 ≤ ticketFactor s a k g := le_min (by norm_num) (by positivity)

def packetFold (s : ℕ) (a : Fin 4) (base : ℕ) : ℕ → ℕ → ℕ → ResultFee → ℚ
  | 0,_,c,E => E [] c
  | l+1,g,c,E =>
    if g = 0 then E [] c else
    ∑ k ∈ Ico base (Wide.Repair.cut s a), ticketFactor s a k g *
      ∑ xs ∈ pairSizes (stampVisit s a k) 1, pairCharge (stampVisit s a k) xs *
        packetFold s a base l (g-capacity s a k) (c+1) (queued E xs)

theorem packet_product (s : ℕ) (a : Fin 4) (k g : ℕ) {xs : Sizes}
    (h : xs ∈ pairSizes (stampVisit s a k) 1) (v : PacketCode) :
    packetPrice s a g (k::v.1,xs ++ v.2.1,v.2.2) =
      ticketFactor s a k g * (pairCharge (stampVisit s a k) xs *
        packetPrice s a (g-capacity s a k) v) := by
  have t := charge_visit (stampVisit s a k) (fun _ E => packetFee s a E v.1) h v.2.1
  simp only [packetPrice,ticketFactor,List.map_cons,ticketCost,packetFee]
  rw [t]
  ring

theorem packet_bound (s : ℕ) (a : Fin 4) (base l g c : ℕ)
    (E : ResultFee) (nn : ∀ xs t, 0 ≤ E xs t) :
    (∑ v ∈ packetCodes s a base l g c, packetPrice s a g v * E v.2.1 v.2.2) ≤
      packetFold s a base l g c E := by
  induction l generalizing g c E with
  | zero => simp [packetCodes,packetPrice,packetFold,ticketCost,charge,packetFee,perm,stopFee]
  | succ l ih =>
    rw [packetCodes,packetFold]
    split
    · simp [packetPrice,ticketCost,charge,packetFee,perm,stopFee]
    have pos (v : PacketCode) : 0 ≤ packetPrice s a g v * E v.2.1 v.2.2 :=
      mul_nonneg (mul_nonneg (ticket_nn _ _ _ _) (charge_nn _ _)) (nn _ _)
    refine (covered_union _ _ _ pos).trans (sum_le_sum fun k _ => ?_)
    rw [mul_sum]
    refine (covered_union _ _ _ pos).trans (sum_le_sum fun xs hx => ?_)
    refine (covered_sum _ _ _ pos).trans ?_
    have a1 := ticketFactor_nn s a k g
    have a2 : 0 ≤ pairCharge (stampVisit s a k) xs := charge_nn _ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ih _ _ (queued E xs) (fun _ _ => nn _ _)) a2) a1)
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun v _ => ?_
    simp only [packet_product s a k g hx v,queued,mul_assoc,le_refl]

#print axioms packet_bound

abbrev RouteFee := ℕ → ℕ → ℕ → ResultFee

def routePrice (s : ℕ) (a : Fin 4) (j r : ℕ) (e : RouteCode) :=
  charge (fun F => sortedFee s a F e.length j r) e.sizes

def routeFold (s q : ℕ) (a : Fin 4) (policy : Policy) :
    ℕ → ℕ → ℕ → ℕ → ℕ → RouteFee → ℚ
  | 0,_,_,_,_,_ => 0
  | fuel+1,j,r,g,c,E =>
    if Hybrid.feasible q s a j g then
      match Hybrid.stop policy j r g with
      | some l => E j g l [] c
      | none =>
        ∑ m ∈ (range (r+1)).filter (fun m => m=0 ∨ (m-1)*capacity s a j < g),
          ∑ xs ∈ pairSizes (stampVisit s a j) m, pairCharge (stampVisit s a j) xs *
            routeFold s q a policy fuel (Hybrid.step j r m) (r-m)
              (g-m*capacity s a j) (c+m) (fun k h l => queued (E k h l) xs)
    else 0

theorem route_product (s : ℕ) (a : Fin 4) (j r m : ℕ) {xs : Sizes}
    (hx : xs ∈ pairSizes (stampVisit s a j) m) (e : RouteCode) :
    routePrice s a j r {e with length := e.length+1, sizes := xs ++ e.sizes} =
      pairCharge (stampVisit s a j) xs * routePrice s a (Hybrid.step j r m) (r-m) e :=
  charge_visit _ (fun k E => sortedFee s a E e.length (Hybrid.step j r k) (r-k)) hx _

theorem route_bound (s q : ℕ) (a : Fin 4) (policy : Policy) (fuel j r g c : ℕ)
    (E : RouteFee) (nn : ∀ b h l xs t, 0 ≤ E b h l xs t) :
    (∑ e ∈ routeCodes s q a policy fuel j r g c,
      routePrice s a j r e * E e.base e.gap e.finish e.sizes e.count) ≤
      routeFold s q a policy fuel j r g c E := by
  induction fuel generalizing j r g c E with
  | zero => simp [routeCodes,routeFold]
  | succ fuel ih =>
    rw [routeCodes,routeFold]
    by_cases feasible : Hybrid.feasible q s a j g
    · rw [if_pos feasible,if_pos feasible]
      cases t : Hybrid.stop policy j r g with
      | some l => simp [routePrice,charge,sortedFee,perm,stopFee]
      | none =>
        have pos (e : RouteCode) : 0 ≤ routePrice s a j r e *
            E e.base e.gap e.finish e.sizes e.count :=
          mul_nonneg (charge_nn _ _) (nn _ _ _ _ _)
        refine (covered_union _ _ _ pos).trans (sum_le_sum fun m _ => ?_)
        refine (covered_union _ _ _ pos).trans (sum_le_sum fun xs hx => ?_)
        refine (covered_sum _ _ _ pos).trans ?_
        have p : 0 ≤ pairCharge (stampVisit s a j) xs := charge_nn _ _
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (ih _ _ _ _ (fun k h l => queued (E k h l) xs) (fun _ _ _ _ _ => nn _ _ _ _ _)) p)
        rw [mul_sum]
        refine sum_le_sum fun e _ => ?_
        simp only [route_product s a j r m hx e,queued,mul_assoc,le_refl]
    simp [feasible]

#print axioms route_bound

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
