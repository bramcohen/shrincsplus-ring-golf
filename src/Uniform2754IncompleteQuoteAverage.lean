import Uniform2754IncompleteSelectedErasure
import Uniform2754LatePrefixTrace
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open RankMask Finset Contacts
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3}

abbrev DateTariff (n : ℕ) := Ticket → (Fin n → Ticket) → (Fin n → ℕ) → ℚ

def selectedQuote (k : Fin 3) (F : DateTariff n) (tr : Trace n j) :
    RouteQuote (Fin n) (Fin n → ℕ) := fun a b =>
  let x := dummy a
  let y := fun i => dummy (b i)
  let r := observed k x y tr (j+1)
  ⟨r,(calendar k x y tr).tests,if Legal k x y tr then F x y r else 0⟩

def selectedPay (k : Fin 3) (F : DateTariff n) (x : Ticket) (y : Fin n → Ticket)
    (tr : Trace n j) := (selectedQuote k F tr x.1 (fun i => (y i).1)).pay x y

theorem payNN {F : DateTariff n} (nn : ∀ x y r, 0 ≤ F x y r)
    (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) : 0 ≤ selectedPay k F x y tr := by
  unfold selectedPay TraceQuote.pay
  apply mul_nonneg
  · simp only [selectedQuote]
    split
    · exact nn _ _ _
    · exact le_rfl
  · unfold Masks.ind
    split <;> norm_num

theorem payCover {F : DateTariff n} (route : ∀ (x : Ticket) (y : Fin n → Ticket) r, F (dummy x.1) (fun i => dummy (y i).1) r = F x y r)
    {x : Ticket} {y : Fin n → Ticket} {p : Fin j → Action n} {r : Fin n → ℕ}
    (e : Stopped.Evidence k x y p r) :
    ∃ tr : Trace n j, observed k x y tr (j+1) = r ∧ F x y r ≤ selectedPay k F x y tr := by
  obtain ⟨tr,l,ok,rfl⟩ := selectedErasure e
  have legal : Legal k (dummy x.1) (fun i => dummy (y i).1) tr :=
    ⟨l.single,l.double,l.idle,l.last⟩
  refine ⟨tr,rfl,?_⟩
  simp only [selectedPay,TraceQuote.pay,selectedQuote,if_pos legal,calendar_route,Masks.ind,if_pos ok,mul_one,route]
  exact le_rfl

theorem selectedAverage (F : DateTariff n) :
    avg (fun x => avg (fun y => ∑ tr : Trace n j, selectedPay k F x y tr)) =
      traceTotal (univ : Finset (Trace n j)) (selectedQuote k F) :=
  traceAverage _ _

#print axioms payNN
#print axioms payCover
#print axioms selectedAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
