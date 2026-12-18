import Uniform2754ChainRepairGapPairs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Plan
open SheetMass
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)
theorem pairedMass (sub : s⊆slotsHere d.w.width d.w.depth) :
    d.mass s ≤ d.prior * SheetMass.expand (SheetMass.shifted s.card (code xs).degree (unused xs).card) (SheetMass.slotRate (y+d.w.offset))
      (GapEdges.survivors (xs.map SheetMass.bare) (GapEdges.seen xs)) s := by
  have fresh (i : Fin n) (m : i∈unused xs) (z : Spot) : d.rateR i z=1/2048 :=
    if_neg fun t => (mem_sdiff.mp m).2 (List.mem_toFinset.mpr t)
  have pos (i z) : 0≤d.rateR i z := by
    unfold rateR
    split
    · exact followNN _ _ _ _
    norm_num
  have cardEq : (names xs).length=(code xs).degree := by
    have nd : (names xs).Nodup := by simp [names,List.nodup_dedup]
    have e : (names xs).toFinset=owners xs := by ext i;exact List.mem_toFinset.trans (nameMembership xs i)
    rw [←List.toFinset_card_of_nodup nd,e]
    rfl
  have q := SheetMass.raised (S:=s) s.card (code xs).degree d.rateR pos (names xs) (by simp [names,List.nodup_dedup])
    univ (unused xs) rfl (GapEdges.retained xs) (y+d.w.offset) (fun a h =>
      ⟨latest xs a,(GapEdges.plan d).lastKept h,(latestSpec xs h).2.1,funext fun _ => if_pos h⟩) (by omega) fresh
  rw [SheetMass.map_eq,GapEdges.retainedMap] at q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q d.priorNN)
  simp only [SheetMass.all,SheetMass.routes,mem_univ,implies_true,filter_true,mul_sum,mass]
  refine sum_le_sum fun a _ => ?_
  rw [prior,mul_assoc,baseMass]
  exact mul_le_mul_of_nonneg_left (SheetMass.charges _ _ _ _ _ _ a
    (fun i z h => d.feeR z (sub h) i)) (probNN _)
#print axioms pairedMass
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

