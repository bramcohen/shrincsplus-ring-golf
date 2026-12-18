import Uniform2754ChainPrefixProofOpenArea
import Uniform2754ChainRepairGapRoles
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


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges
def tileRate (c : ℕ) (z : Tile) : ℚ := 1 + 4 * min 1 ((c:ℚ) * (1/2^(11-z.1)))

theorem tileProduct {xs : Demand n} (reg : Regular xs) {c d : ℕ} (cd : c ≤ d) :
    (∏ a ∈ (names xs).toFinset, (1 + 4 * min 1 ((c:ℚ) * markRate (latest xs a)))) ≤
    ∏ z ∈ (xs.map forget).toFinset, tileRate d z := by
  let F := fun a => forget (latest xs a)
  have inj : Set.InjOn F ((names xs).toFinset : Set (Fin n)) := by
    intro a ha b hb e
    have p := latestSpec xs (List.mem_toFinset.mp ha)
    have q := latestSpec xs (List.mem_toFinset.mp hb)
    have w := List.inj_on_of_nodup_map reg.nd p.1 q.1 e
    exact p.2.1.symm.trans ((congrArg Mark.key w).trans q.2.1)
  have sub : (names xs).toFinset.image F ⊆ (xs.map forget).toFinset := by
    intro z h
    obtain ⟨a,m,rfl⟩ := mem_image.mp h
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (latestSpec xs (List.mem_toFinset.mp m)).1)
  have one (z : Tile) : 1 ≤ tileRate d z := by
    unfold tileRate
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (prod_le_prod_of_subset_of_one_le sub (f:=tileRate d) (fun z _ => zero_le_one.trans (one z)) (fun z _ _ => one z))
  rw [prod_image inj]
  refine prod_le_prod (fun a _ => by unfold markRate; positivity) ?_
  intro a _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_min le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cd) (by unfold markRate; positivity))) (by norm_num))

theorem slotCount {g : ℤ} {h : ℕ} (pos : 0 < g) (last : h=1 ∨ h=2) :
    (slotsHere g h).card ≤ 3*g.toNat+2 := by
  unfold slotsHere
  refine card_biUnion_le.trans ((sum_le_sum fun _ _ => card_image_le).trans ?_)
  rcases last with rfl|rfl <;> simp [sum_range_succ, Int.card_Icc, size] <;> omega
#print axioms tileProduct
#print axioms slotCount
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
