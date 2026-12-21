import Uniform2754ChainRepairGapLoadRoute
import Uniform2754ChainRepairGapLoadBand
import Uniform2754ChainRepairGapBands
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired.Forest
variable {b : Fin 11} {i : Fin 63} {c : ℕ}

theorem menuPaid (lo : 29 ≤ n) (hi : n ≤ 73) (hj : 4*b.val+c < 26) (hc : c < 4)
    (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11)
    (V : Tier → ℚ)
    (test : ∀ s,Tier.ok n s → Menu n k hj w hw (b.val+1)
      (forecast n k (4*b.val+c) s) (V s)) :
    Paid k n b c (lengthEvent (4*b.val+c) i)
      (fun g r => V (grouping n c (Single.summary b.val g) r)) := by
  intro z s A S M g g₀ d inner T p change inc
  let F := singleRoster p hj w hw (b.val+1) s
  rcases test _ (attainable change.legal c T.card) with e|e
  · obtain ⟨R,u,J,y,Y,np,check,keys,lg,pos,site,nv,bill⟩ := e
    obtain ⟨W,prices,le⟩ := reduced (emptyRoster n k hj w hw) (M:=partFee k g₀ b.val c T.card)
      (partFeeEnd _ _ _ _ _) lg pos site nv bill
    apply cellPrice _ _ _ _ _ _ A inc
    have nc : 0 ≤ partBase k M (4*b.val+c) (b.val+1) z s :=
      mul_nonneg (volPos ..).le
        (prod_nonneg fun a _ => div_nonneg ((Nat.cast_nonneg _).trans (p.stage a).mass) (by positivity))
    have other := fun a => (entry F a).d.residualBill lo hi np
      (targetLoose (by omega : b.val+1 ≤ 10) s.2)
      (fun z => ownerLoose (by omega : b.val+1 ≤ 10) (A z) (fun j => s.1 j z)) check
    have e := sharpSweep F (singleRate p hj w hw (b.val+1) s) nc (partFeeNN k g₀ b.val c T.card)
      (singleRoll p hj w hw (b.val+1) s hc change) R (l:=b.val+1) lo hi
      (fun _ _ h => ⟨targetLoose h s.2,fun a => ownerLoose h (A a) (fun i => s.1 i a)⟩)
      np other J (coveredBy _ keys) W (by simpa only [geom,F,singleRoster,emptyRoster] using prices)
    rw [←one_mul (avg _),←one_pow (need n (4*b.val+c+12) F.w.depth F.w.width)]
    exact (regional F _ (fun _ _ t => t.2.2) (le_refl (1:ℚ))
      (fun _ _ t => ⟨(),mem_univ _,t.1,t.2.1⟩)).trans (e.trans (mul_le_mul_of_nonneg_left le nc))
  rcases e with direct | e
  · obtain ⟨_,p44,D,o,R,Z,J,route,hd,ho,hr,roll,ex,bill⟩ := direct
    apply cellPrice _ _ _ _ _ _ A inc
    let C := partBase k M (4*b.val+c) (b.val+1) z s
    have nn : 0 ≤ C := mul_nonneg (volPos ..).le
      (prod_nonneg fun a _ => div_nonneg ((Nat.cast_nonneg _).trans (p.stage a).mass) (by positivity))
    have all : ∀ h,partFee k g₀ b.val c T.card h ≤ R*o^h := by
      intro h
      by_cases t : h ≤ n
      · exact roll _ t
      rw [partFeeEnd _ _ _ _ _ _ (not_le.mp t)]
      exact mul_nonneg hr (pow_nonneg ho _)
    have bound := sweep F (singleRate p hj w hw (b.val+1) s) J
      (coveredBy _ (layouts ex _)) hd ho (mul_nonneg nn hr) (le_refl (0:ℚ))
      (fun a => (singleRoll p hj w hw (b.val+1) s hc change a).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (all a) nn))
      Z 0 (by norm_num)
    rw [pow_zero,div_one,mul_assoc] at bound
    have main := Grouped.direct univ (entry F) hd lo hi Z route bound
    rw [mul_left_comm p44] at main
    apply le_of_mul_le_mul_left _ (pow_pos (show 0<D by linarith)
      (need n (4*b.val+c+12) w.depth w.width))
    rw [mul_left_comm (D^_) (Paired.Forest.volume .. * _)]
    refine (regional F _ (fun _ _ t => t.2.2) hd
      (fun _ _ t => ⟨(),mem_univ _,t.1,t.2.1⟩)).trans ?_
    exact main.trans (mul_le_mul_of_nonneg_left bill nn)
  obtain ⟨B,m,v,u,D,o,R,Z,W,cert,cut,route,start,stop,hd,ho,hr,zero,roll,tiles,bill⟩ := e
  refine boundedCell p hj w hw (b.val+1) s hc change lo hi cert cut (by omega) route
    start stop hd ho hr ?_ Z zero W ?_ bill S inc
  · intro h
    by_cases t : h ≤ n
    · exact roll _ t
    rw [partFeeEnd _ _ _ _ _ _ (not_le.mp t)]
    exact mul_nonneg hr (pow_nonneg ho _)
  intro h t ne
  obtain ⟨J,x,ex,hx,nz,y⟩ := tiles h t ne
  refine ⟨J,x,coveredBy _ (layouts ex _),hx,nz,?_⟩
  simpa only [cost,geom,singleRoster,emptyRoster] using y

theorem viaWordMenu (lo : 29 ≤ n) (hi : n ≤ 73) (hj : 4*b.val+c < 26) (hc : c < 4)
    (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11)
    (V : Tier → ℚ) (nn : ∀ s,0 ≤ V s)
    (test : ∀ s,Tier.ok n s → Menu n k hj w hw (b.val+1)
      (forecast n k (4*b.val+c) s) (V s))
    (Q : ℕ → Paired.Scalar)
    (desc : Single.WordCheck (n:=n) (Event.width k) b c
      (fun g r => V (grouping n c (Single.summary b.val g) r)) Q) :
    occurrenceCost (lengthEvent (4*b.val+c) i) k n ≤
      Load.unitCap k * Paired.starting (Event.width k) n false (Q 0) := by
  refine Single.finalPrice (V:=fun g r => V (grouping n c (Single.summary b.val g) r)) (by omega) hc (fun _ _ h => h.1.1.1) (fun _ _ => nn _)
    (menuPaid lo hi hj hc w hw V test) Q desc

theorem viaMenu (lo : 29 ≤ n) (hi : n ≤ 73) (hj : 4*b.val+c < 26) (hc : c < 4)
    (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11)
    (V : Tier → ℚ) (nn : ∀ s,0 ≤ V s)
    (test : ∀ s,Tier.ok n s → Menu n k hj w hw (b.val+1)
      (forecast n k (4*b.val+c) s) (V s))
    (Q : ℕ → Paired.Scalar)
    (desc : Single.PackedCheck n (Event.width k) b c
      (fun g r => V (grouping n c g r)) Q) :
    occurrenceCost (lengthEvent (4*b.val+c) i) k n ≤
      Load.unitCap k * Paired.starting (Event.width k) n false (Q 0) := by
  have hu : Width (Event.width k) := by unfold Width;fin_cases k <;> decide +kernel
  exact viaWordMenu lo hi hj hc w hw V nn test Q (desc.toWord hu)
#print axioms viaMenu
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

