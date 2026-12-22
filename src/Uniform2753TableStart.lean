import Uniform2754ChainPrefixProofCross
import Uniform2754ChainOrderedProofNative
import Uniform2754ChainRepairGapClipGrow
import Uniform2754ChainPrefixProofBeginning
import Uniform2754ChainPrefixProofLastUpper

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}

namespace Mixed.Combine
variable {ι : Type} (s : Finset ι) (a : ι → ℚ)
def mix (v : ι → ℚ) : ℚ := ∑ r ∈ s, a r * v r
theorem sumMix {X : Type} (D : Finset X) (v : X → ι → ℚ) :
    ∑ x ∈ D, mix s a (v x) = mix s a (fun r => ∑ x ∈ D, v x r) := by
  unfold mix
  simp only [mul_sum]
  rw [sum_comm]
theorem mulMix (c : ℚ) (v : ι → ℚ) :
    c * mix s a v = mix s a (fun r => c * v r) := by
  unfold mix
  rw [mul_sum]
  exact sum_congr rfl fun r _ => mul_left_comm ..
theorem divMix (v : ι → ℚ) (c : ℚ) :
    mix s a v / c = mix s a (fun r => v r / c) := by
  unfold mix
  simp only [sum_div,mul_div_assoc]
theorem avgMix {X : Type} [Fintype X] (v : X → ι → ℚ) :
    avg (fun x => mix s a (v x)) = mix s a (fun r => avg (fun x => v x r)) := by
  unfold avg
  rw [sumMix,divMix]
def together (L : ι → Local (Fin n)) : Local (Fin n) :=
  fun i j g => mix s a (fun r => L r i j g)
theorem linearMix (u b : ℕ) (x : Bits 4) (L : ι → Local (Fin n))
    (i j : Bool) (g : Fin n → Status) :
    linear u b x best (together s a L) i j g =
      mix s a (fun r => linear u b x best (L r) i j g) := by
  simp only [linear,advanceFee,jointSum,quoteWord,together,mulMix,sumMix,divMix]
theorem lastMix (b : Fin 11) (c u : ℕ) (V : ι → (Fin n → Status) → ℚ) :
    Native.last b c u (fun g => mix s a (fun r => V r g)) =
      together s a (fun r => Native.last b c u (V r)) := by
  funext i j g
  simp only [Native.last,Native.menuFee,together,mulMix,sumMix,avgMix]
#print axioms linearMix
#print axioms lastMix
end Mixed.Combine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}

namespace Mixed.Combine
variable {ι : Type} (s : Finset ι) (a : ι → ℚ)
theorem runMix (u : ℕ) (b : Fin 11) (L : ι → Local (Fin n)) (t : ℕ) :
    run u b (together s a L) t = together s a (fun r => run u b (L r) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i j g
    simp only [run,ih,linearMix,avgMix,together]

def initial (u : ℕ) (b : Fin 11) (L : Local (Fin n)) :=
  normalized u false (fun _ => run u b L b.val)

theorem initialMix (u : ℕ) (b : Fin 11) (L : ι → Local (Fin n)) :
    initial u b (together s a L) = mix s a (fun r => initial u b (L r)) := by
  unfold initial normalized numerator
  rw [runMix]
  simp only [together,mulMix,sumMix,divMix]

theorem estimate {u : ℕ} (hu : Width u) (b : Fin 11) (c : ℕ)
    (nn : ∀ r ∈ s, 0 ≤ a r)
    (V : ι → (Fin n → Status) → ℚ)
    (Q : ι → ℕ → Scalar)
    (rows : ∀ r ∈ s, GridRows u n b (Q r))
    (last : ∀ r ∈ s, ∀ i j g w, Tracks b.val g w →
      Native.last b c u (V r) i j g ≤ Q r b.val i j w) :
    initial u b (Native.last b c u (fun g => mix s a (fun r => V r g))) ≤
      mix s a (fun r => starting u n false (Q r 0)) := by
  rw [lastMix,initialMix]
  exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
    (firstPrice hu (Q r) (rows r hr) _ (last r hr) false) (nn r hr)
#print axioms estimate
end Mixed.Combine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}

namespace Mixed.Combine
/-- A single grid suffices for all degrees in a group. The scale factor can
    depend on the degree but is constant across states of the grid. -/
theorem sharedGrid {u : ℕ} (hu : Width u) (b : Fin 11)
    (Q : ℕ → Scalar) (rows : GridRows u n b Q) (L : Local (Fin n))
    {v : ℚ} (hv : 0 < v)
    (last : ∀ i j f w, Tracks b.val f w → v * L i j f ≤ Q b.val i j w) :
    initial u b L ≤ starting u n false (Q 0) / v := by
  rw [le_div_iff₀ hv,mul_comm]
  let one : Finset ℕ := {0}
  have eq : v * initial u b L =
      initial u b (together one (fun _ => v) (fun _ => L)) := by
    rw [initialMix]
    simp [one,mix]
  rw [eq]
  apply firstPrice hu Q rows
  intro i j f w track
  simpa only [one,together,mix,sum_singleton] using last i j f w track

theorem sharedBound {u : ℕ} (hu : Width u) (b : Fin 11) (c : ℕ)
    (s : Finset ℕ) (a : ℕ → ℚ) (nn : ∀ r ∈ s, 0 ≤ a r)
    (V : ℕ → (Fin n → Status) → ℚ) (Q : ℕ → ℕ → Scalar)
    (group : ℕ → ℕ)
    (rows : ∀ r ∈ s, GridRows u n b (Q (group r)))
    (last : ∀ r ∈ s, ∀ i j g w, Tracks b.val g w →
      134^r * Native.last b c u (V r) i j g ≤ Q (group r) b.val i j w) :
    initial u b (Native.last b c u (fun g => mix s a (fun r => V r g))) ≤
      mix s a (fun r => starting u n false (Q (group r) 0) / 134^r) := by
  rw [lastMix,initialMix]
  exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
    (sharedGrid hu b _ (rows r hr) _ (by positivity : (0:ℚ) < 134^r) (last r hr)) (nn r hr)
#print axioms sharedBound
end Mixed.Combine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}

open Cut
namespace Mixed.Phys
variable {k : Fin 3} {b : Fin 11} {c : ℕ} {P : Occurrence}

open Mixed.Combine
theorem costExact (hc : c<4) (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (Y : Core k → (Bool → (Fin n → Status) → ℚ)) (U : Coin → (Bool → (Fin n → Status) → ℚ)) (L : Local (Fin n))
    (o : ∀ z, Ranked k z b.val (resample k n (4*b.val+c) P z) (Y z))
    (proj : ∀ z : Core k, ∀ d i g, Unique b.val g → Y z i g ≤ U (takeChanges (z.2,d)) i g)
    (fresh : Fresh b.val U) (exit : ∀ i j g, Unique b.val g → avg (fun x => U x i g) ≤ L i j g) :
    occurrenceCost P k n ≤ Load.unitCap k * Mixed.Combine.initial (Event.width k) b L := by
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
  have h := (assembleRanks k n b.val (4*b.val+c) (by omega) eq P (resamplePoint eq P hp)
    o proj t)
  simpa only [Mixed.Combine.initial,normalized,numerator,R,Nat.sub_zero,u] using h

theorem nativeCostExact (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (V : (Fin n → Status) → ℚ) (nn : ∀ g,0 ≤ V g)
    (pay : Native.Paid k n b c P V) :
    occurrenceCost P k n ≤ Load.unitCap k * Mixed.Combine.initial (Event.width k) b (Native.last b c (Event.width k) V) := by
  refine costExact hc hp (fun z => Native.partialBill c z b V)
    (Native.exitBill b c (Event.width k) V) (Native.last b c (Event.width k) V)
    ?_ (fun z d i g _ => (Native.stencilEq z d i g).le) (Native.stencilFresh _) ?_
  · intro z
    exact ⟨resamplePos P z, Native.partialBillPos nn z, Native.conditioned hn hc hp nn pay z⟩
  intro i j g _
  exact (Native.stencilMean _ i g).le

#print axioms nativeCostExact
end Mixed.Phys
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}

namespace Mixed.Combine
open Packed Coarse
theorem packedStart {u : ℕ} (hu : Width u) (b : Fin 11)
    (s : ℕ) (hs : 0 < s) (C : Cuts) (T : Packed.Page)
    (L : Local (Fin n)) {v : ℚ} (hv : 0 < v)
    (cap : Controls n b.val (fun i j f => v * L i j f) (unpackPool s T.pooled))
    (last : ∀ i j f w, Tracks b.val f w → v * L i j f ≤ decode s T.detailed i j w) :
    initial u b L ≤ ((rootCharge u n b C T : ℚ) / ((u:ℚ)^n*s)) / v := by
  let F := atBlock u n b C T
  have z : F b.val = T := lastBlock ..
  have h := Packed.realize (u:=u) (b:=b) (n:=n) (s:=s) hu
    (fun a => (F a).detailed) (fun a => (F a).pooled) C (Packed.checked u n b C T hu s hs)
  rw [le_div_iff₀ hv,mul_comm,rootCharge,←beginningEq]
  have eq : v * initial u b L = initial u b (fun i j f => v * L i j f) := by
    have m := initialMix ({0} : Finset ℕ) (fun _ => v) u b (fun _ => L)
    have hL : together ({0} : Finset ℕ) (fun _ => v) (fun _ => L) =
        (fun i j f => v * L i j f) := by
      funext i j f
      simp only [together,mix,sum_singleton]
    rw [hL] at m
    simpa only [mix,sum_singleton] using m.symm
  rw [eq]
  refine Coarse.firstPrice hu (fun a => decode s (F a).detailed)
    (fun a => unpackPool s (F a).pooled) C h.1 h.2 _ ?_ ?_ false
  · rw [z]; exact last
  · rw [z]; exact cap
#print axioms packedStart
end Mixed.Combine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}

namespace Mixed.Combine
open Packed Coarse
open Ending _root_.Alias29.Radix
theorem scaledLast (u : ℕ) (b : Fin 11) (c : ℕ) (v : ℚ)
    (V : (Fin n → Status) → ℚ) :
    Native.last b c u (fun f => v * V f) =
      (fun i j g => v * Native.last b c u V i j g) := by
  have h := lastMix ({0} : Finset ℕ) (fun _ => v) b c u (fun _ => V)
  funext i j g
  simpa only [together,mix,sum_singleton] using congrFun (congrFun (congrFun h i) j) g

theorem tableStart {u : ℕ} (hu : Width u) (b : Fin 11) (c : ℕ)
    (hb : 2 ≤ b.val) (hc : c < 4) (hn : n ≤ 28)
    (D : ℕ) (hd : 0 < D) (C : Cuts) (J : Window → TailTable) (F : ℕ → ℕ → TailTable)
    (V : (Fin n → Status) → ℚ) (v : ℚ) (hv : 0 < v)
    (pool : ∀ w : Window, ∀ r, w.x+w.y+w.z ≤ r → w.k+r ≤ n →
      Dominates b u w (fun f => v * V f) (Ending.bill (F w.k r) D))
    (fine : ∀ w : Window, w.k+w.x+w.y+w.z ≤ n →
      Dominates b u w (fun f => v * V f) (Ending.bill (J w) D)) :
    initial u b (Native.last b c u V) ≤
      ((rootCharge u n b C (page b n u (library 28 b c) J F) : ℚ) /
        ((u:ℚ)^n * Packed.scale u b.val n D)) / v := by
  have hs : 0 < Packed.scale u b.val n D := by
    have hp := Packed.denPos hu b.val
    have hl := (limits b.val).1
    unfold Packed.scale denominator
    positivity
  refine packedStart hu b _ hs C _ _ hv ?_ ?_
  · rw [←scaledLast]
    exact upperPool hu hn hb hc pool J
  intro i j g w tr
  have step := upperPage hu hn hb hc fine F i j tr
  rw [scaledLast] at step
  exact step
#print axioms tableStart
end Mixed.Combine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
