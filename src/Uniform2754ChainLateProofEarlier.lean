import Uniform2754ChainLateProofPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
variable {n j h : ℕ} {k : Fin 3} {x : Ticket}

theorem Population.rateNN (v : Population k n j x) (a : Fin n) : 0 ≤ v.unit a := by
  have w : 1 ≤ degreeScale k.val (j+1) := le_max_left ..
  apply mul_nonneg _ (div_nonneg (by linarith : 0 ≤ degreeScale k.val (j+1)) (by norm_num : (0:ℚ) ≤ 2048))
  unfold Population.base datedRate
  split_ifs <;> positivity

def Population.price (v : Population k n j x) (d : ℕ) :=
  (probability (history v.H) * 2) * orderedCost univ v.unit d

variable {I : Type}

theorem earlier (s : Finset I) (v : I → Population k n j x)
    (m : ℕ) (P : Bucket n → Prop) (hh : h ≤ 11) (last : j+h ≤ 46)
    (cover : ∀ b, P b → ∃ a ∈ s, history (v a).H b) :
    probability (bySize k x j h m P) ≤ (templates h m).card *
      ∑ a ∈ s, (v a).price (degree h m) := by
  refine mixture (A:=fun _ => P) s x m hh (fun a => probability (history (v a).H) * 2)
    (fun a => (v a).unit) (fun a => history (v a).H)
    (fun a _ => mul_nonneg (probNN _) (by norm_num)) (fun a _ => (v a).rateNN) cover ?_
  intro a _ b xs hb e _
  have sub : ∀ y ∈ retain h m xs, y ∈ xs := by
    unfold retain
    split
    · exact fun _ hy => member hy
    exact fun _ hy => hy
  refine ((v a).upper hh last hb e _ sub).trans ?_
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun u _ => (v a).rateNN u))
  exact mul_le_mul_of_nonneg_left (by unfold sizeFactor;split <;> norm_num) (probNN _)

theorem invoice (hn : n ≤ 28) (hj : j < 46) (lo : 2 ≤ h) (hh : h ≤ 11)
    (last : j+h ≤ 46) (c : Fin 9) (P : Ticket → Bucket n → Prop)
    (seen : ∀ b, Exposed k (j+1) (fun x => P x b))
    (needed : ∀ b x, completeClass j h hh c k n b x → P x b)
    (s : Ticket → Finset I) (v : ∀ x, I → Population k n j x)
    (cover : ∀ x b, P x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)
    (nn : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j h hh c) k n ≤ projectedBill n j h c M :=
  moment hn hj lo hh c seen needed (fun x d => ∑ a ∈ s x, (v x a).price d) M
    (fun x m _ => earlier (s x) (v x) m (P x) hh last (cover x)) upper nn
#print axioms invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
