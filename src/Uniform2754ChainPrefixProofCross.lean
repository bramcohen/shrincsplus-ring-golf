import Uniform2754ChainPrefixProofWholeProof
import Uniform2754ChainPrefixProofBoth
import Uniform2754ChainRepairGapClipGrow
import Uniform2754ChainPrefixProofRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed
variable {u : ℕ} {b : Fin 11}

def localPrice (u a n : ℕ) (w : Window) (i j : Bool) (F : Scalar) (x y : ℕ) :=
  max 0 (avg (fun t => wholeRow u a n w i j F t (fun d => if d then y else x)))

def GridRows (u n : ℕ) (b : Fin 11) (Q : ℕ → Scalar) :=
  ∀ a, a < b.val → ∀ i j (w : Window), w.k+w.x+w.y+w.z ≤ n →
    schedule (grid n u a w) (localPrice u a n w i j (Q (a+1))) 0 0 ≤ Q a i j w

def run (u : ℕ) (b : Fin 11) (L : Local (Fin n)) : ℕ → Local (Fin n)
  | 0 => L
  | t+1 => fun i j g => avg (fun f => linear u (b.val-(t+1)) f best (run u b L t) i j g)

theorem chain (hu : Width u) (Q : ℕ → Scalar) (rows : GridRows u n b Q)
    (L : Local (Fin n)) (last : ∀ i j g w, Tracks b.val g w → L i j g ≤ Q b.val i j w)
    (t : ℕ) (ht : t ≤ b.val) (i j : Bool) (g : Fin n → Status) (w : Window)
    (h : Tracks (b.val-t) g w) : run u b L t i j g ≤ Q (b.val-t) i j w := by
  induction t generalizing i j g w with
  | zero => exact last i j g w h
  | succ t ih =>
    let a := b.val-(t+1)
    have ha : a < b.val := by unfold a;omega
    have size := h.size
    rw [Fintype.card_fin] at size
    rw [run]
    refine (wholeStep (u:=u) i j h (L:=run u b L t) (F:=Q (a+1)) ?_).trans ?_
    · rw [show a+1=b.val-t by unfold a;omega]
      exact ih (by omega)
    rw [Fintype.card_fin]
    refine le_trans ?_ ((Mixed.blockPrice hu (ha.trans b.isLt) h
      (localPrice u a n w i j (Q (a+1))) (fun _ _ => le_max_left ..)).trans (rows a ha i j w size))
    apply sum_le_sum
    intro p _
    have eq : (fun d : Bool => if d then load p true else load p false) = load p := by
      funext d;cases d <;> rfl
    unfold localPrice
    rw [eq]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (prod_nonneg fun _ _ => rateNonneg ..)

theorem root (K : Finset (Fin n)) : Tracks 0 (rootGroup K) (origin K.card) := by
  have d := rootWindow K
  refine ⟨⟨d.reach.1,?_⟩,d.k,d.x,d.y,d.z,d.tx,d.ty,d.tz,by simp [origin],by simp [origin],by simp [origin],d.size⟩
  intro i j _ _ e _
  by_cases a : i ∈ K <;> simp [rootGroup,a,badge] at e

theorem firstPrice (hu : Width u) (Q : ℕ → Scalar) (rows : GridRows u n b Q)
    (L : Local (Fin n)) (last : ∀ i j g w, Tracks b.val g w → L i j g ≤ Q b.val i j w)
    (seen : Bool) :
    normalized u seen (fun _ => run u b L b.val) ≤ starting u n seen (Q 0) := by
  let f (t : ℕ) := ((u-1:ℕ):ℚ)^(n-t) * Q 0 false seen (origin t)
  have z : starting u n seen (Q 0) = (∑ K : Finset (Fin n), f K.card) / (u:ℚ)^n := by
    rw [←powerset_univ,sum_powerset_apply_card]
    simp [starting,f,nsmul_eq_mul]
  rw [normalized,z,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  simp only [Fintype.card_fin,f]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using chain hu Q rows L last b.val le_rfl false seen (rootGroup K) (origin K.card)
    (by rw [Nat.sub_self];exact root K)

end Mixed
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Phys
open Cut
variable {k : Fin 3} {b : Fin 11} {c : ℕ} {P : Occurrence}

theorem cost (hc : c<4) (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (Y : Core k → Bill (Fin n)) (U : Coin → Bill (Fin n)) (L : Local (Fin n))
    (o : ∀ z, Ranked k z b.val (resample k n (4*b.val+c) P z) (Y z))
    (proj : ∀ z : Core k, ∀ d i g, Unique b.val g → Y z i g ≤ U (takeChanges (z.2,d)) i g)
    (fresh : Fresh b.val U) (exit : ∀ i j g, Unique b.val g → avg (fun x => U x i g) ≤ L i j g)
    (Q : ℕ → Scalar) (rows : GridRows (Event.width k) n b Q)
    (last : ∀ i j g w, Tracks b.val g w → L i j g ≤ Q b.val i j w) :
    occurrenceCost P k n ≤ Load.unitCap k * starting (Event.width k) n false (Q 0) := by
  let u := Event.width k
  let R : Quotes (Fin n) := fun a => run u b L (b.val-a)
  have eq : b.val=(4*b.val+c)/4 := by omega
  have t : Table u b.val U R := by
    refine ⟨fresh,?_,?_⟩
    · intro i j g p
      simp only [R,Nat.sub_self,run]
      exact exit i j g p
    intro a h i j g _
    unfold R
    rw [show b.val-a=b.val-(a+1)+1 by omega,run,show b.val-(b.val-(a+1)+1)=a by omega]
  refine (assembleRanks k n b.val (4*b.val+c) (by omega) eq P (resamplePoint eq P hp)
    o proj t).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  have z := firstPrice (widthOK k) Q rows L last false
  simpa only [normalized,numerator,R,Nat.sub_zero,u] using z

end Mixed.Phys
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
