import Uniform2754IncompleteCutWord
import Uniform2754HighSourceOrbitFirstRoleRankRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
variable {d B : ℕ} {k : Fin 3}

def ranksOf (z : Population n) : DrawRanks n := (z.1.2,fun i => (z.2 i).2)

def futureOnly (d : ℕ) (C : DrawRanks n → Prop) :=
  ∀ u v : DrawRanks n, sameLate d u.1 v.1 → (∀ i, sameLate d (u.2 i) (v.2 i)) → (C u ↔ C v)

/-- Refresh each entire rank word simultaneously. No digit independence
inside a rank word is needed. -/
theorem separateRanks (P : Population n → Prop)
    (stay : ∀ z v, P (rerankAll d z v) ↔ P z)
    {C : DrawRanks n → Prop} (late : futureOnly d C) :
    probability (fun z => P z ∧ C (ranksOf z)) = probability P * probability C := by
  have ind (z : Population n) : Masks.ind (P z ∧ C (ranksOf z)) =
      Masks.ind (P z) * Masks.ind (C (ranksOf z)) := by
    unfold Masks.ind; split_ifs <;> norm_num <;> tauto
  unfold probability
  simp_rw [ind]
  rw [rankAverage (fun z => Masks.ind (C (ranksOf z))) (tradeAll d) (tradeBack d)
    (fun z => stay z.1 z.2)]
  have eq (x : Population n) (y : DrawRanks n) :
      C (ranksOf (tradeAll d (x,y)).1) ↔ C y :=
    late _ _ (sameRefresh _ _ _) (fun _ => sameRefresh _ _ _)
  simp_rw [eq]
  rw [mul_comm,← avgTimes]
  exact congrArg avg (funext fun _ => mul_comm _ _)

private theorem pathTapes (k : Fin 3) (b c : Bucket n)
    (same : ∀ i, (b i).1 = (c i).1) : Event.tapes k b = Event.tapes k c := by
  unfold Event.tapes
  congr 1
  · funext i
    rw [samePath k (x:=b i) (y:=c i) (same i)]
  · funext i j
    unfold Event.turn
    rw [same i]

private theorem turnsEq {x y : Ticket} (h : x.1 = y.1) (i : ℕ) (w : List Bool) :
    turns x i w ↔ turns y i w := by
  induction w generalizing i with
  | nil => simp only [turns]
  | cons b w ih => simp only [turns,Event.turn,h,ih]

theorem validStay (k : Fin 3) (x y : Ticket) (b c : Bucket n)
    (tx : x.1=y.1) (tb : ∀ j, (b j).1=(c j).1)
    (ux : agree d x.2 y.2) (ub : ∀ j, agree d (b j).2 (c j).2)
    {i : ℕ} (early : i/4 < d) :
    Event.valid k b x i ↔ Event.valid k c y i := by
  simp only [Event.valid,Valid,GoodSend,pathTapes k b c tb,samePath k tx,
    Function.comp_apply,digitEq (x:=x) (y:=y) ux early,
    fun j => digitEq (x:=b j) (y:=c j) (ub j) early]

private theorem keep (k : Fin 3) (x y : Ticket) (b c : Bucket n)
    (tx : x.1=y.1) (tb : ∀ j, (b j).1=(c j).1)
    (ux : agree d x.2 y.2) (ub : ∀ j, agree d (b j).2 (c j).2)
    {Q : Ticket → Prop} {A : Family n} (face : Bool) (S : Finset (Fin n))
    (u : Fin n → Role) (bs : List Bool)
    (eq : B = 4*d) (q : loose d Q) (a : ∀ i, loose d (A i)) :
    ((passed k b Q t B x ∧ turns x B bs) ∧ joint k B face A S u ((Event.path k x).site B) b) ↔
    ((passed k c Q t B y ∧ turns y B bs) ∧ joint k B face A S u ((Event.path k y).site B) c) := by
  simp only [passed,joint,history,visit,looseEquiv q x y tx ux,turnsEq tx,
    samePath k tx,fun i => samePath k (x:=b i) (y:=c i) (tb i),
    fun i => turnsEq (x:=b i) (y:=c i) (tb i),
    fun i => looseEquiv (a i) _ _ (tb i) (ub i)]
  refine and_congr (and_congr (and_congr Iff.rfl ?_) Iff.rfl) Iff.rfl
  refine forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun h => ?_
  exact validStay k x y b c tx tb ux ub (by omega)

private theorem swapProb {α β : Type} [Fintype α] [Fintype β] (T : α × β → Prop) :
    probability T = probability (fun z : β × α => T (z.2,z.1)) :=
  avgCongr (Equiv.prodComm α β) (fun z => Masks.ind (T z))

private theorem rerankProp (d : ℕ) (x : Ticket) (v : Rank) :
    (rerank d x v).1 = x.1 ∧ agree d (rerank d x v).2 x.2 :=
  by simp only [rerank,agreeRefresh,and_self]

theorem splitStable (P : Bucket n × Ticket → Prop)
    (stay : ∀ (x y : Ticket) (b c : Bucket n), x.1 = y.1 → (∀ i, (b i).1 = (c i).1) →
      agree d x.2 y.2 → (∀ i, agree d (b i).2 (c i).2) → (P (b,x) ↔ P (c,y)))
    {C : DrawRanks n → Prop} (late : futureOnly d C) :
    probability (fun z => P z ∧ C (ranksOf (z.2,z.1))) = probability P * probability C := by
  rw [swapProb,swapProb P]
  refine separateRanks (fun z => P (z.2,z.1)) ?_ late
  intro z v
  exact stay (rerank d z.1 v.1) z.1 (fun i => rerank d (z.2 i) (v.2 i)) z.2
    (rerankProp d z.1 v.1).1 (fun i => (rerankProp d (z.2 i) (v.2 i)).1)
    (rerankProp d z.1 v.1).2 (fun i => (rerankProp d (z.2 i) (v.2 i)).2)

theorem splitAssignment {Q : Ticket → Prop} {A : Family n}
    (face : Bool) (S : Finset (Fin n)) (u : Fin n → Role) (bs : List Bool)
    (eq : B = 4*d) (q : loose d Q) (a : ∀ i, loose d (A i))
    {C : DrawRanks n → Prop} (late : futureOnly d C) :
    let P := fun z : Bucket n × Ticket =>
      (passed k z.1 Q t B z.2 ∧ turns z.2 B bs) ∧ joint k B face A S u ((Event.path k z.2).site B) z.1
    probability (fun z => P z ∧ C (ranksOf (z.2,z.1))) = probability P * probability C := by
  intro P
  exact splitStable P (fun x y b c tx tb ux ub =>
    keep (t:=t) k x y b c tx tb ux ub face S u bs eq q a) late

#print axioms splitAssignment
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
