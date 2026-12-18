import Alias29ContactsPairCutSample
import Alias29ContactsPairCutRanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10500

variable (k : Fin 3) (n b i : ℕ) (hi : i<44) (e : b=i/4)
  (P : Occurrence) (hp : ∀ a x, P k n a x → deepAt i k n a x)

include e hp in
theorem implied (z : Core k) (a : Fin n → Core k) (r : Ranks (Fin n)) (v : Extras k n)
    (h : event k n P z a r v) :
    before (routeOf k z) (routeOf k ∘ a) b 0 false r := by
  let y := (reorder k n).symm (z,a,r,v)
  have t : before (target k y.2) (HPath k y.1) b 0 false (trials k y.1 y.2) := by
    have l := (hp y.1 y.2 h).2
    refine ⟨by simp,?_⟩
    intro j _ u
    have d : j<44 := by have := l.1;omega
    by_cases q : covered (target k y.2) (HPath k y.1) (trials k y.1 y.2) j
    · exact Or.inl q
    exact Or.inr (fromImmediate k y.1 y.2 d q
      ((l.2.2.2 j (by omega)).resolve_left (mt (trialEq k y.1 y.2 d).mpr q)))
  simpa only [target,HPath,trials,y,reorder,Equiv.coe_fn_symm_mk,Equiv.apply_symm_apply] using t

include hi e hp in
theorem ticketBound (T : Core k → Tail (Fin n)) (F : Core k → Fee (Fin n))
    (s : ∀ z, Residual b (T z) (F z)) (h : Point k n b P T) :
    occurrenceCost P k n ≤ Load.unitCap k * avg (fun z => avg (fun a : Fin n → Core k =>
       priceTo (routeOf k z) b (F z) b false (routeOf k ∘ a))) := by
  rw [rearrange]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro z
  apply avgMono
  intro a
  refine le_trans ?_ (ranks _ b _ (by omega) (s z) b le_rfl false)
  apply avgMono
  intro r
  rw [Nat.sub_self,localFee]
  split
  · have t := h z a r
    by_cases d : 0=b
    · rw [if_pos d]
      simpa [←d,request] using t
    rw [if_neg d];exact t
  rename_i j
  have u (v : Extras k n) : ¬event k n P z a r v := mt (implied k n b i e P hp z a r v) j
  simp [observedAt,Masks.ind,u,avg]
#print axioms ticketBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
