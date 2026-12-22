import Uniform2754CompletePacketBound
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

def assemble (e : RouteCode) (v : PacketCode) : RecordCode :=
  (some (e.length,e.base,e.gap,e.finish,v.1),e.sizes ++ v.2.1,v.2.2)

theorem assemble_price {s r c j : ℕ} {a : Fin 4} {policy : Policy}
    {e : RouteCode} {v : PacketCode}
    (he : e ∈ routeCodes s q a policy j 1 r g c)
    (hv : v ∈ packetCodes s a e.base e.finish e.gap e.count) :
    recordPrice s r a (assemble e v) =
      routePrice s a 1 r e * packetPrice s a e.gap v := by
  have t := (route_read he).join (packetFee s a stopFee v.1) v.2.1
  simp only [recordPrice,assemble,sketchCost,sketchFee,perm_add,Nat.cast_mul,
    routePrice,packetPrice]
  rw [t,charge_eq (route_read he),charge_eq (packet_read hv),←mul_div_assoc,div_mul_div_comm]
  ring

theorem packet_nn (s : ℕ) (a : Fin 4) (b l g c : ℕ) (E : ResultFee)
    (nn : ∀ xs t, 0 ≤ E xs t) : 0 ≤ packetFold s a b l g c E := by
  refine le_trans ?_ (packet_bound s a b l g c E nn)
  exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (ticket_nn _ _ _ _) (charge_nn _ _)) (nn _ _)

theorem record_direct {s r c : ℕ} {a : Fin 4} (xs : Sizes) :
    max (recordPrice s r a (none,xs,c)) 0 = pairCharge (stampVisit s a 0) xs := by
  simp only [recordPrice,sketchCost,sketchFee,one_mul,pairCharge,charge]

def recordFold (s q : ℕ) (a : Fin 4) (policy : Policy) (r g c : ℕ) (E : ResultFee) :=
  (if 0 < g ∧ ¬(Hybrid.feasible q s a 1 g ∧ Hybrid.stop policy 1 r g = some 0) then ∑ xs ∈ pairSizes (stampVisit s a 0) 1,
    pairCharge (stampVisit s a 0) xs * E xs (c+1) else 0) +
  routeFold s q a policy (Wide.Repair.cut s a+r+1) 1 r g c
    (fun b h l xs t => packetFold s a b l h t (queued E xs))

theorem record_bound (s q : ℕ) (a : Fin 4) (policy : Policy) (r g c : ℕ)
    (E : ResultFee) (nn : ∀ xs t, 0 ≤ E xs t) :
    (∑ u ∈ recordCodes s q a policy r g c, recordPrice s r a u * E u.2.1 u.2.2) ≤
      recordFold s q a policy r g c E := by
  let F := fun u : RecordCode => max (recordPrice s r a u) 0 * E u.2.1 u.2.2
  have pos (u : RecordCode) : 0 ≤ F u := mul_nonneg (le_max_right _ _) (nn _ _)
  have enlarge : (∑ u ∈ recordCodes s q a policy r g c, recordPrice s r a u * E u.2.1 u.2.2) =
      ∑ u ∈ recordCodes s q a policy r g c, F u := by
    refine sum_congr rfl fun u hu => ?_
    simp only [F,max_eq_left (record_nn hu)]
  have union (A B : Finset RecordCode) :
      (∑ u ∈ A ∪ B, F u) ≤ (∑ u ∈ A, F u) + ∑ u ∈ B, F u := by
    rw [←sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => pos _)
  rw [enlarge,recordCodes,recordFold]
  refine (union _ _).trans (add_le_add ?_ ?_)
  · split
    · refine (covered_sum _ _ _ pos).trans (sum_le_sum fun xs _ => ?_)
      simp only [F,record_direct (s:=s) (r:=r) (c:=c+1) (a:=a) xs,le_refl]
    simp
  refine (covered_union _ _ _ pos).trans ?_
  refine le_trans ?_ (route_bound s q a policy _ _ _ _ _
    (fun b h l xs t => packetFold s a b l h t (queued E xs))
    (fun _ _ _ _ _ => packet_nn _ _ _ _ _ _ _ (fun _ _ => nn _ _)))
  refine sum_le_sum fun e he => ?_
  refine (covered_sum _ _ _ pos).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (packet_bound s a _ _ _ _ (queued E e.sizes) (fun _ _ => nn _ _)) (charge_nn _ _))
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  change F (assemble e v) ≤ _
  have p : 0 ≤ routePrice s a 1 r e * packetPrice s a e.gap v :=
    mul_nonneg (charge_nn _ _) (mul_nonneg (ticket_nn _ _ _ _) (charge_nn _ _))
  unfold F
  rw [assemble_price he hv,max_eq_left p,mul_assoc]
  exact le_rfl

#print axioms record_bound

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
