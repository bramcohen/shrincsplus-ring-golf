import Uniform2754ChainRepairGapOriginCell
import Uniform2754ChainRepairGapClipSingle

/-! At the origin the pending menu has one silent choice. Evaluate
the five centered choices by the packed digit counts at block zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u k : ℕ} {s : Summary}


def rootNumerator (c : ℕ) (a : Fin (radix 0)) (z : Masks.Mask) :=
  ((rootRuns.map Choice.plain).map (fun r =>
    mass16 c .centered none r *
      oneCount 0 r (testRank 0 a (fun i => decide (i.val ≤ c) && z i)))).sum

theorem center_zero (u c : ℕ) (a : Fin (radix 0)) (z : Masks.Mask) :
    single u 0 (fun _ => false) none .centered none c (fun r => stripAt 0 c r a z) =
      (rootNumerator c a z : ℚ) / (16 * radix 0) := by
  let L := rootRuns.map Choice.plain
  have ok : ∀ r ∈ L, r.run.valid := by
    change ∀ r ∈ [Choice.plain (.initial 0),.plain (.initial 1),.plain (.initial 2),
      .plain (.initial 3),.plain (.initial 4)], r.run.valid
    simp [Choice.run,Run.valid]
  have e (T : Choice → ℕ) : (L.map T).sum = ∑ j : Fin L.length, T (L.get j) := by
    have v : (List.ofFn L.get).map T = L.map T := by rw [List.ofFn_get]
    rw [←v,List.map_ofFn,List.sum_ofFn];rfl
  rw [single,rootNumerator,e,Nat.cast_sum,sum_div]
  change (∑ j : Fin L.length, shortRaw 0 c .centered none (L.get j) *
    stripAt 0 c (L.get j) a z) = _
  apply sum_congr rfl
  intro j _
  rw [measured,stripCount _ _ _ _ _ (ok _ (L.get_mem j)),Nat.cast_mul]
  simp only [Fin.val_zero]
  ring

theorem pending_zero (u c : ℕ) (a : Fin (radix 0)) (z : Masks.Mask) :
    single u 0 (fun _ => false) none .pending none c (fun r => stripAt 0 c r a z) = 1 := by
  have hit (x : Fin (radix 0)) : clearAt 0 c (.plain .dark) x a z := by
    intro i _
    simp [Choice.run,Run.atSlot,Event.bid]
  have strip : stripAt 0 c (.plain .dark) a z = 1 := by
    simp only [stripAt,Masks.ind,hit,ite_true]
    have : Nonempty (Fin (radix (0 : Fin 11).val)) := ⟨a⟩
    exact avgConst _
  rw [single]
  let L := [Choice.plain .dark]
  change (∑ j : Fin 1, shortRaw 0 c .pending none (L.get j) *
    stripAt 0 c (L.get j) a z) = _
  rw [Fin.sum_univ_one]
  change shortRaw 0 c .pending none (.plain .dark) * stripAt 0 c (.plain .dark) a z = _
  rw [strip,measured]
  norm_num [mass16,band,Choice.shape]

theorem freePower_zero (u n k c : ℕ) (a : Fin (radix 0)) (z : Masks.Mask) :
    freePower u 0 n k c (fun r => stripAt 0 c r a z) =
      ((rootNumerator c a z : ℚ) / (16 * radix 0)) ^ k := by
  rw [freePower,center_zero,pending_zero,one_pow,mul_one]

#print axioms freePower_zero
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
