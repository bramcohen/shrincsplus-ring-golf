import Uniform2754ChainPrefixProofWholeProof
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {u b : ℕ} {g : Fin n → Status} {w : Window}

abbrev Price := Bool → Bool → ℕ → ℕ → ℚ

def shifted (n r a : ℕ) (P : Price) : Scalar :=
  fun i j w => P i j w.k (min (n-w.k) (r+(a-w.k)))

def Controls (n b : ℕ) (L : Local (Fin n)) (P : Price) :=
  ∀ i j g w r, Tracks b g w → w.x+w.y+w.z ≤ r → r ≤ n-w.k → L i j g ≤ P i j w.k r

theorem reduced (h : Tracks b g w) (x : Bits 4) (i j : Bool) (p : Pick (Fin n))
    (v : weight g u b p ≠ 0) {P : Price} {L : Local (Fin n)}
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (next : Controls n (b+1) L P) :
    wholePanel g u b x L i j p ≤ wholeOriented g u b x (shifted n r (w.k+load p false+load p true) P) w i j p := by
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro z _
  simp only [quoteWord]
  split
  · rename_i e
    subst p
    have f : Flow b u g (picked y) :=
      ⟨h.reach.1,v,fun t => noIdle (y:=picked y t) (s:=g t) (u:=u) (f:=stencil b x)
        (l:=role l t) (List.get_mem ..),onlyFour y⟩
    have t := shiftWindow f h
    rw [moveCount h.reach.1 f.idle,h.k] at t
    apply mul_le_mul_of_nonneg_left
    · refine mul_le_mul_of_nonneg_left ?_ (nonnegAvg _)
      unfold shifted
      refine next _ _ _ _ _ t ?_ (min_le_left _ _)
      have sz := t.size
      simp only [Mixed.move,Fintype.card_fin] at sz ⊢
      omega
    apply prod_nonneg
    intro j _
    unfold basePrice;split <;> positivity
  exact le_rfl

def pooledRow (u b q k r : ℕ) (i j : Bool) (P : Price) (x : Bits 4) (v : Bool → ℕ) :=
  ∑ d : Mask, let m := needMask i d
    resolve m (fun a _ => readPrice q b (matrixPower u b q k v m (stencil b x) a d)
      (fun s => P (pending d) (paid j d) s (min (q-s) (r+(k+v false+v true-s))))) /
        (radix b:ℚ)^q

def price (u b n k r : ℕ) (i j : Bool) (P : Price) (a l : ℕ) :=
  max 0 (avg (fun x => pooledRow u b n k r i j P x (fun d => if d then l else a)))

theorem cheap (i j : Bool) (h : Tracks b g w) {P : Price} {L : Local (Fin n)}
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (next : Controls n (b+1) L P)
    (p : Pick (Fin n)) (e : weight g u b p ≠ 0) :
    avg (fun x => Mixed.wholePanel g u b x L i j p) ≤
      price u b n w.k r i j P (load p false) (load p true) := by
  have eq : (fun d : Bool => if d then load p true else load p false) = load p := by
    funext d;cases d <;> rfl
  rw [price,eq]
  refine le_trans (avgMono fun x => ?_) (le_max_right ..)
  refine (reduced h x i j p e r lo next).trans (le_of_eq ?_)
  unfold pooledRow Mixed.wholeOriented
  refine sum_congr rfl fun d _ => ?_
  dsimp only
  have z := Mixed.wholeRead (f:=stencil b x) (m:=needMask i d) d (fun _ s =>
    P (pending d) (paid j d) s (min (n-s) (r+(w.k+load p false+load p true-s)))) h e
  simp only [Fintype.card_fin] at z ⊢
  exact congrArg (· / _) z

#print axioms cheap
end Mixed.Coarse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
