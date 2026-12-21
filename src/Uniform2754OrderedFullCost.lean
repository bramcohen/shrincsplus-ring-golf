import Uniform2754OrderedFullStep
import Uniform2754ChainPrefixProofFineCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Fine
open Cut Phys
variable {u : ℕ} {b : Fin 11}

theorem fullChain (hu : Width u) (Q : ℕ → Scalar) (rows : GridRows u n b Q)
    (L : Local (Fin n)) (last : ∀ i j g w, Tracks b.val g w → FullTag b.val g w → L i j g ≤ Q b.val i j w)
    (t : ℕ) (ht : t ≤ b.val) (i j : Bool) (g : Fin n → Status) (w : Window)
    (h : Tracks (b.val-t) g w) (tag : FullTag (b.val-t) g w) : run u b L t i j g ≤ Q (b.val-t) i j w := by
  induction t generalizing i j g w with
  | zero => exact last i j g w h tag
  | succ t ih =>
    let a := b.val-(t+1)
    have ha : a < b.val := by unfold a;omega
    have size := h.size
    rw [Fintype.card_fin] at size
    rw [run]
    refine (fullStep (u:=u) i j h (L:=run u b L t) (F:=Q (a+1)) ?_).trans ?_
    · rw [show a+1=b.val-t by unfold a;omega]
      exact ih (by omega)
    rw [Fintype.card_fin]
    refine le_trans ?_ ((Fine.blockPrice hu (ha.trans b.isLt) h
      (localPrice u a n w i j (Q (a+1))) (fun _ _ => le_max_left ..)).trans (rows a ha i j w size))
    apply sum_le_sum
    intro p _
    have eq : (fun d : Bool => if d then load p true else load p false) = load p := by
      funext d;cases d <;> rfl
    unfold localPrice
    rw [eq]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (prod_nonneg fun _ _ => rateNonneg ..)

theorem fullFirstPrice (hu : Width u) (Q : ℕ → Scalar) (rows : GridRows u n b Q)
    (L : Local (Fin n)) (last : ∀ i j g w, Tracks b.val g w → FullTag b.val g w → L i j g ≤ Q b.val i j w)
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
  simpa using fullChain hu Q rows L last b.val le_rfl false seen (rootGroup K) (origin K.card)
    (by rw [Nat.sub_self];exact root K)
    (by
      rw [Nat.sub_self]
      intro j h
      cases eq : rootGroup K j <;> simp [eq,ageAt] at h)


variable {k : Fin 3} {c : ℕ} {P : Occurrence}
theorem fullCost (hc : c<4) (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (Y : Core k → Bill (Fin n)) (U : Coin → Bill (Fin n)) (L : Local (Fin n))
    (o : ∀ z, Ranked k z b.val (resample k n (4*b.val+c) P z) (Y z))
    (proj : ∀ z : Core k, ∀ d i g, Unique b.val g → Y z i g ≤ U (takeChanges (z.2,d)) i g)
    (fresh : Phys.Fresh b.val U) (exit : ∀ i j g, Unique b.val g → avg (fun x => U x i g) ≤ L i j g)
    (Q : ℕ → Scalar) (rows : GridRows (Event.width k) n b Q)
    (last : ∀ i j g w, Tracks b.val g w → FullTag b.val g w → L i j g ≤ Q b.val i j w) :
    occurrenceCost P k n ≤ Load.unitCap k * starting (Event.width k) n false (Q 0) := by
  let u := Event.width k
  let R : Quotes (Fin n) := fun a => run u b L (b.val-a)
  have eq : b.val=(4*b.val+c)/4 := by omega
  have t : Phys.Table u b.val U R := by
    refine ⟨fresh,?_,?_⟩
    · intro i j g p
      simp only [R,Nat.sub_self,run]
      exact exit i j g p
    intro a h i j g _
    unfold R
    rw [show b.val-a=b.val-(a+1)+1 by omega,run,show b.val-(b.val-(a+1)+1)=a by omega]
  refine (Phys.assembleRanks k n b.val (4*b.val+c) (by omega) eq P (resamplePoint eq P hp)
    o proj t).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  have z := fullFirstPrice (widthOK k) Q rows L last false
  simpa only [normalized,numerator,R,Nat.sub_zero,u] using z

theorem fullNativeCost (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (V : (Fin n → Status) → ℚ) (nn : ∀ g,0 ≤ V g)
    (pay : Native.Paid k n b c P V)
    (Q : ℕ → Scalar) (rows : GridRows (Event.width k) n b Q)
    (last : ∀ i j g w, Tracks b.val g w → FullTag b.val g w →
      Native.last b c (Event.width k) V i j g ≤ Q b.val i j w) :
    occurrenceCost P k n ≤ Load.unitCap k * starting (Event.width k) n false (Q 0) := by
  refine fullCost hc hp (fun z => Native.partialBill c z b V)
    (Native.exitBill b c (Event.width k) V) (Native.last b c (Event.width k) V)
    ?_ (fun z d i g _ => (Native.stencilEq z d i g).le) (Native.stencilFresh _) ?_ Q rows last
  · intro z
    exact ⟨resamplePos P z, Native.partialBillPos nn z, Native.conditioned hn hc hp nn pay z⟩
  intro i j g _
  exact (Native.stencilMean _ i g).le


#print axioms fullNativeCost
end Mixed.Fine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
