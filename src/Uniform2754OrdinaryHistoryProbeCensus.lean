import Uniform2754OrdinaryHistoryProbeCamp
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Compare
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {A B S T : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T]
variable {d n j : ℕ} (s : Screen j) (view : Trace A B d → Claims)
def census (p : Trace A B d → ℚ) (n : ℕ) :=
  ∑ b,∑ U ∈ (s.U b).powerset,(-1:ℚ)^U.card *
    (∑ y,Masks.ind (silent view j b U y) * p y)^n

theorem censusEq (p : Trace A B d → ℚ) (n : ℕ) :
    expense p (screenedFee (n:=n) s view) = census s view p n := by
  unfold expense screenedFee census
  simp_rw [signedFee,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  have e := Fintype.prod_sum (fun (_ : Fin n) (y : Trace A B d) =>
    Masks.ind (silent view j b U y) * p y)
  rw [prod_const,card_univ,Fintype.card_fin] at e
  rw [e,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [prod_mul_distrib,mul_assoc]

theorem assessed {k : Fin 3} {r : Ticket} (n : ℕ)
    {K : Hidden A B S} {H : Hidden A B T} (F : Mixture K H) (u : S)
    (f : Ticket → Trace A B d)
    (localMatch : ∀ a b q,q ∈ insert (.early j b) (s.U b) →
      (view (f a) q ↔ probe k j r a q))
    (law : ∀ x : Trace A B d,freq f x ≤ K.score u (List.ofFn x.1) x.2) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤ census s view (F.bill u) n := by
  rw [←censusEq]
  exact F.charge u f _ (screenedPos _ _) (covers s view _ localMatch) law

#print axioms assessed
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
