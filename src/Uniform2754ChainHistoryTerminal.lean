import Uniform2754ChainHistoryFlow
import Alias29ContactsPairEnd

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts Finset PhysicalRanks DeltaReturn
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def targetMass : Kind → ℚ
  | .center => 1
  | _ => 0

def edgeMass : Kind → ℚ
  | .fresh | .older => 8/2048
  | .free => 1/2048
  | _ => 0

theorem center_eq (g : Status) : (g.live.toNat : ℚ) = targetMass (kind 11 g) := by
  cases g <;> simp only [kind,ageKind,Status.live] <;> (try split_ifs) <;> norm_num [targetMass]

theorem valid (c : Kind) : targetMass c + 6 * edgeMass c ≤ 1 := by
  cases c <;> norm_num [targetMass,edgeMass]

theorem cap_rate (g : Status) (og : ordinary g) :
    g.guardRate ≤ edgeMass (kind 11 g) := by
  cases g with
  | centered | pending => norm_num [Status.guardRate,kind,edgeMass]
  | released a i rad tag =>
    obtain ⟨e,rfl⟩ := og
    rcases e with rfl|rfl
    all_goals
      simp only [kind,Status.guardRate,ageKind,blocks,guard,premium,if_true]
      split_ifs <;> first | omega | norm_num [edgeMass]

variable {X H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {p : X → Path}
  {key : X → Fin u} {w : Path} {S : H → Finset X} {M : H → ℚ} {g : H → Status}

theorem endLaw (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, History p key w (S j) 11 (M j) (g j))
    (og : ∀ j, ordinary (g j)) (j : H) :
    Bounds (w.site 44) (distribution p (S j) (M j) (w.site 44))
      (targetMass (kind 11 (g j))) (edgeMass (kind 11 (g j))) := by
  have a := (terminalLaw hu hw (old j)).1
  exact ⟨a.pos,a.total,a.center.trans (center_eq _).le,
    fun s hs => (a.other s hs).trans (cap_rate _ (og j)),valid _⟩

def cohort (g : H → Status) (c : Kind) := univ.filter fun j => kind 11 (g j) = c
def recent (g : H → Status) := univ.filter fun j =>
  kind 11 (g j) = .fresh ∨ kind 11 (g j) = .older

theorem factor_eq (g : H → Status) (c : HitKey) :
    PhysicalRanks.factor (fun j => targetMass (kind 11 (g j))) (fun j => edgeMass (kind 11 (g j))) c =
      guardPoly (cohort g .center).card (cohort g .free).card (recent g).card (recent g).card c := by
  have eq (j : H) :
      PhysicalRanks.price c (targetMass (kind 11 (g j))) (edgeMass (kind 11 (g j))) =
        Frame.cell (cohort g .center) (PhysicalRanks.price c 1 0) j *
        Frame.cell (cohort g .free) (PhysicalRanks.price c 0 (1/2048)) j *
        Frame.cell (recent g) (PhysicalRanks.price c 0 (1/256)) j := by
    have hz : PhysicalRanks.price c 0 0 = 1 := by simp [PhysicalRanks.price]
    simp only [Frame.cell,cohort,recent,mem_filter,mem_univ,true_and]
    cases kind 11 (g j) <;> simp [targetMass,edgeMass,hz] <;> norm_num
  rw [PhysicalRanks.factor]
  simp_rw [eq,prod_mul_distrib,Frame.prodCell]
  simp [guardPoly]

def finalFee (g : H → Status) (sq : Bool) :=
  let k := (cohort g .center).card
  let l := (cohort g .free).card
  let z := (recent g).card
  (Saturate.amount k l z z sq:ℚ) / (Saturate.denom*2048^(l+z))

theorem finalCap (g : H → Status) :
    packedOne (fun j => targetMass (kind 11 (g j))) (fun j => edgeMass (kind 11 (g j))) ≤ finalFee g false ∧
    packedPair (fun j => targetMass (kind 11 (g j))) (fun j => edgeMass (kind 11 (g j))) ≤ finalFee g true := by
  let k := (cohort g .center).card
  let l := (cohort g .free).card
  let z := (recent g).card
  have a := Saturate.pair (actualSchedule l z z le_rfl) (Fin k)
  rw [Fintype.card_fin] at a
  have e : PhysicalRanks.factor (fun j => targetMass (kind 11 (g j))) (fun j => edgeMass (kind 11 (g j))) =
      PhysicalRanks.factor (PhysicalRanks.centered (Fin k) _) (PhysicalRanks.edge (Fin k)
        (actualProb l z z)) := by
    funext c
    rw [factor_eq,ticketFactor]
  rw [packedOne,packedPair,e]
  exact a

theorem terminal [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, History p key w (S j) 11 (M j) (g j)) (og : ∀ j, ordinary (g j)) (sq : Bool) :
    (∑ a ∈ Fintype.piFinset S, momentAt (w.site 44) (sitesOf p a) (if sq then 2 else 1)) ≤
      (∏ j, M j)*finalFee g sq := by
  let site := w.site 44
  let W := fun j => distribution p (S j) (M j) site
  have a := physicalPacked site W _ _ (endLaw hu hw old og)
  have b : PhysicalRanks.moment site W (if sq then 2 else 1) ≤ finalFee g sq := by
    cases sq
    · exact a.1.trans (finalCap g).1
    exact a.2.trans (finalCap g).2
  have nz (j) := (Nat.cast_nonneg _).trans (totalHistory hu hw (old j))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (prod_nonneg fun j _ => nz j))
  rw [countProjection p S (fun e => momentAt (w.site 44) e (if sq then 2 else 1)),
    momentEq,mul_sum]
  apply sum_le_sum
  intro e _
  rw [←mul_assoc,←prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => by positivity)
    (fun j _ => (terminalLaw hu hw (old j)).2 (e j))) (momentPositive ..)

#print axioms terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
