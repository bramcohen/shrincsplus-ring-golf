import Uniform2754ChainHistoryGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts Finset PhysicalRanks DeltaReturn
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

variable {X H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {p : X → Path}
  {key : X → Fin u} {w : Path} {S : H → Finset X} {M : H → ℚ} {g : H → Status}

def ticket (g : H → Status) (j : H) : ℚ := 6 * tightEdge (kind 11 (g j)) / 2048

omit [Fintype H] [DecidableEq H] in
theorem ticketOK (g : H → Status) (j : H) : 0 ≤ ticket g j ∧ ticket g j ≤ 1 := by
  unfold ticket
  cases kind 11 (g j) <;> norm_num [tightEdge]

def tightPrice (g : H → Status) (sq : Bool) :=
  Saturate.run (fun i => Saturate.cell (cohort g .center).card i sq)
    (univ.toList.map (ticket g)) 0

theorem repack (g : H → Status) (c : HitKey) :
    PhysicalRanks.factor (fun j => targetMass (kind 11 (g j))) (fun j => tightEdge (kind 11 (g j))/2048) c =
      PhysicalRanks.factor (PhysicalRanks.centered (Fin (cohort g .center).card) H)
        (PhysicalRanks.edge (Fin (cohort g .center).card) (ticket g)) c := by
  have eq (j : H) :
      PhysicalRanks.price c (targetMass (kind 11 (g j))) (tightEdge (kind 11 (g j))/2048) =
        Frame.cell (cohort g .center) (PhysicalRanks.price c 1 0) j *
        PhysicalRanks.price c 0 (ticket g j/6) := by
    have hz : PhysicalRanks.price c 0 0 = 1 := by simp [PhysicalRanks.price]
    simp only [Frame.cell,cohort,mem_filter,mem_univ,true_and,ticket]
    cases kind 11 (g j) <;> simp [targetMass,tightEdge,hz] <;> norm_num
  rw [PhysicalRanks.factor,PhysicalRanks.factor,Fintype.prod_sum_type]
  simp_rw [eq,prod_mul_distrib,Frame.prodCell]
  simp only [PhysicalRanks.centered,PhysicalRanks.edge,Sum.elim_inl,Sum.elim_inr,
    prod_const,card_univ,Fintype.card_fin]

theorem tightCaps (g : H → Status) :
    packedOne (fun j => targetMass (kind 11 (g j))) (fun j => tightEdge (kind 11 (g j))/2048) ≤ tightPrice g false ∧
    packedPair (fun j => targetMass (kind 11 (g j))) (fun j => tightEdge (kind 11 (g j))/2048) ≤ tightPrice g true := by
  have e := funext (repack g)
  rw [packedOne,packedPair,e]
  have a := saturatedFirst (K:=Fin (cohort g .center).card) (ticket g) (ticketOK g)
  have b := saturatedSecond (K:=Fin (cohort g .center).card) (ticket g) (ticketOK g)
  rw [Fintype.card_fin,Saturate.atZero] at a b
  exact ⟨a,b⟩

theorem terminalFrom [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, History p key w (S j) 11 (M j) (g j)) 
    {t : H → Status} (law : ∀ j, Bounds (w.site 44) (distribution p (S j) (M j) (w.site 44))
      (targetMass (kind 11 (t j))) (tightEdge (kind 11 (t j))/2048)) (sq : Bool) :
    (∑ a ∈ Fintype.piFinset S, momentAt (w.site 44) (sitesOf p a) (if sq then 2 else 1)) ≤
      (∏ j, M j)*tightPrice t sq := by
  let site := w.site 44
  let W := fun j => distribution p (S j) (M j) site
  have a := physicalPacked site W _ _ law
  have b : PhysicalRanks.moment site W (if sq then 2 else 1) ≤ tightPrice t sq := by
    cases sq
    · exact a.1.trans (tightCaps t).1
    exact a.2.trans (tightCaps t).2
  have nz (j) := (Nat.cast_nonneg _).trans (totalHistory hu hw (old j))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (prod_nonneg fun j _ => nz j))
  rw [countProjection p S (fun e => momentAt (w.site 44) e (if sq then 2 else 1)),
    momentEq,mul_sum]
  apply sum_le_sum
  intro e _
  rw [←mul_assoc,←prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => by positivity)
    (fun j _ => (terminalLaw hu hw (old j)).2 (e j))) (momentPositive ..)

theorem tightTerminal [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, History p key w (S j) 11 (M j) (g j)) (og : ∀ j, ordinary (g j)) (sq : Bool) :
    (∑ a ∈ Fintype.piFinset S, momentAt (w.site 44) (sitesOf p a) (if sq then 2 else 1)) ≤
      (∏ j, M j)*tightPrice g sq := by
  exact terminalFrom (t:=g) hu hw old (fun j => tightLaw hu hw (old j) (og j)) sq

#print axioms tightTerminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
