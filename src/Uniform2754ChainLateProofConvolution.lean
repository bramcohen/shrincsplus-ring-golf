import Uniform2754ChainLateProofIntervals
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000
variable {B : Type} [Fintype B] [DecidableEq B]

def addOne (h : B → ℕ) (v : B) := fun b => h b + if v=b then 1 else 0

def convolution (w : B → ℚ) (P : (B → ℕ) → ℚ) : ℕ → (B → ℕ) → ℚ
  | 0,h => P h
  | m+1,h => ∑ b, w b * convolution w P m (addOne h b)

def splitLabel (m : ℕ) : (Fin (m+1) → B) ≃ B × (Fin m → B) where
  toFun g := (g 0,fun i => g i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by funext i;cases i using Fin.cases <;> simp
  right_inv p := by simp

omit [Fintype B] in
theorem freqStep (b : B) (g : Fin n → B) (v : B) :
    freq (Fin.cons b g : Fin (n+1) → B) v = (if b=v then 1 else 0) + freq g v := by
  have eq {m : ℕ} (a : Fin m → B) : freq a v = ∑ i, if a i=v then 1 else (0:ℕ) := by
    simp [freq]
  rw [eq,eq,Fin.sum_univ_succ]
  simp

theorem allLabelsSum (w : B → ℚ) (P : (B → ℕ) → ℚ) (m : ℕ) (h : B → ℕ) :
    (∑ g : Fin m → B, P (fun v => h v + freq g v) * ∏ i, w (g i)) =
      convolution w P m h := by
  induction m generalizing h with
  | zero => simp [convolution,freq]
  | succ m ih =>
    rw [← Equiv.sum_comp (splitLabel (B:=B) m).symm,Fintype.sum_prod_type,convolution]
    apply sum_congr rfl
    intro b _
    rw [← ih,mul_sum]
    apply sum_congr rfl
    intro g _
    simp only [splitLabel,Equiv.coe_fn_symm_mk,Fin.prod_univ_succ,Fin.cons_zero,
      Fin.cons_succ,freqStep,addOne,add_assoc]
    ring

theorem convolveWords (k : Fin 3) (x : Ticket) (n j : ℕ) (code : Ticket → ℕ → B)
    (P : (B → ℕ) → ℚ) :
    wordSum k n j x code P =
      convolution (fun b => avg (wordMultiplicity k x j code b)) P n 0 := by
  rw [← groupedWords,wordAverage k x j code (fun g : Fin n → B => P (freq g)),← allLabelsSum]
  apply sum_congr rfl
  intro g _
  simp only [Pi.zero_apply,zero_add,typeProduct g (fun b => avg (wordMultiplicity k x j code b))]
  rfl

local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _

theorem convolutionCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x =>
      convolution (routeRate x : Label k j → ℚ) (groupPrice n p) n 0) := by
  refine le_trans (trafficHistogram k hn hj p (labelCode k j)
      (fun _ => groupPrice n p) ?_ (fun _ _ _ h => labelPrice h)) ?_
  · intro _ _
    unfold groupPrice
    split
    · exact le_max_left _ _
    · exact le_rfl
  · apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply avgMono
    intro x
    rw [convolveWords]
    have eq : labelRate k j x = routeRate x := funext fun v => rateExact x v hj
    change convolution (labelRate k j x) _ _ _ ≤ _
    rw [eq]

#print axioms convolutionCensus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
