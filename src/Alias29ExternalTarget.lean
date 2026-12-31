import Alias29ExternalPush
import Alias29ExternalProjection
import Alias29HeaderClose
namespace Short2755.Primary.RootGame.Alias29.Event
open Contacts PhysicalRanks Finset ShrincsGolfCandidate.CodeW
open _root_.Alias29.Digest (Ticket)
open _root_.Alias29.Header.Price (firstCount first possible endpoint priceAt chargeSuffix feasible)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

def startDigit (v : Paths.Vector11) := Masks.ind (Paths.ordinary v 0 = 0)
theorem first_mean : umean Paths.Vector11 startDigit = firstCount/255 := by
  let : ∀ i : Fin 11, Nonempty (Fin (Paths.radix i.val)) :=
    fun i => ⟨⟨0,(Paths.limits i).1⟩⟩
  refine (umean_congr (fun v => congrArg Masks.ind (congrArg (· = 0)
    (Paths.ordinaryAt v 0 0 rfl)))).trans ?_
  refine (FitsCert.one (fun i : Fin 11 => Fin (Paths.radix i.val)) 0
    (fun w => Masks.ind (Paths.digitAt 0 w 0 = 0))).trans ?_
  rw [umean,_root_.Alias29.Header.Price.first]
  have check : ∀ w : Fin 255, Masks.ind (Paths.digitAt 0 w 0 = 0) =
      if Paths.digitAt 0 w 0 = 0 then (1:ℚ) else 0 := by
    intro w
    unfold Masks.ind
    split_ifs <;> rfl
  change (∑ w : Fin 255, Masks.ind (Paths.digitAt 0 w 0 = 0))/(Fintype.card (Fin 255):ℚ) = _
  simp only [check,←sum_filter,sum_const,nsmul_eq_mul,mul_one,Fintype.card_fin]
  have h : (univ.filter (fun w : Fin 255 => Paths.digitAt 0 w 0 = 0)).card = 87 := by
    decide +kernel
  exact congrArg (fun n : ℕ => (n:ℚ)/255) h

def splitPack (k : Fin 3) (q : ℕ) : (Fin q → Packed k) ≃
    (Fin q → Prefix k) × (Fin q → Pairing) × (Fin q → Paths.Vector11 × Other k) where
  toFun v := (fun i => (v i).1,fun i => (v i).2.1,fun i => (v i).2.2)
  invFun p i := (p.1 i,p.2.1 i,p.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def eval {k : Fin 3} {q : ℕ} (o : Fin (width k)) (a : Bool) (z : Site)
    (v : Fin q → Packed k) : Column → ℚ := fun c =>
  if possible o a (fun i => (v i).1)
  then Masks.ind (Guard (fun i => out (v i).1.val (v i).2.1) (realize z c)) else 0

theorem eval_mean (k : Fin 3) (q : ℕ) (o : Fin (width k)) (a : Bool) (z : Site) :
    umean (Fin q → Packed k) (fun v => umean Column (eval o a z v)) * (firstCount/255) =
      priceAt k q o a z := by
  let : Nonempty (Other k) := ⟨⟨0,by positivity⟩⟩
  let : Nonempty Paths.Vector11 := ⟨fun i => ⟨0,(Paths.limits i).1⟩⟩
  let : Nonempty Column := Fintype.card_pos_iff.mp (by rw [cardColumn];decide)
  rw [←umean_equiv (splitPack k q).symm,umean_prod]
  unfold _root_.Alias29.Header.Price.priceAt
  congr 1
  trans umean (Fin q → Prefix k) (fun w =>
    if possible o a w then chargeSuffix z (fun i => (w i).val) else 0)
  · apply umean_congr
    intro w
    rw [umean_prod]
    simp only [splitPack,Equiv.coe_fn_symm_mk]
    unfold eval
    simp only [umean_const]
    by_cases h : possible o a w
    · simp only [if_pos h]
      exact guard_law z (fun i => (w i).val)
    · simp only [if_neg h,umean_const]
  rw [umean,←sum_filter,sum_div,Fintype.card_fun]
  apply sum_congr rfl
  intro w _
  rw [show Fintype.card (Prefix k) = _root_.Alias29.Header.Price.volume (width k) from Fintype.card_fin _]
  simp only [prod_const,card_univ,Fintype.card_fin,Prefix,width,Nat.cast_pow,div_pow,one_pow]
  ring
#print axioms eval_mean
end
end Short2755.Primary.RootGame.Alias29.Event

-- rss41004
