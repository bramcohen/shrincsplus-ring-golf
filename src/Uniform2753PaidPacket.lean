import Uniform2754ChainOrderedProofNative40
import Uniform2754ChainOrderedProofNativeBits
import Uniform2754ChainPrefixProofOpenCharge
import Uniform2753FiniteOpen
import Uniform2754ChainRepairGapPatch
import Uniform2753PacketFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Paired.Forest (fixedCell patchCore)
open Reentry.Paired.Forest.Single.Native

namespace OpenPacket
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open GapEdges
theorem activeTerminal (k : Fin 3) (B : ℕ) (s : Ranks (Fin n)) (h : Bucket n) :
    Event.terminal k ∘ activeBucket k B s h = Event.terminal k ∘ h := by
  funext i
  rw [Function.comp_apply, Function.comp_apply, ←sameEnd k, ←sameEnd k (h i)]
  simp only [activeBucket,activeTicket,Equiv.apply_symm_apply]

def pathsToTapes (f : Fin n → Contacts.Path) : Tapes (Fin n) :=
  ⟨fun i => (f i).site,fun i => (f i).dir,fun i => (f i).follows⟩

theorem rebidOpen (j B g : ℕ) (z : Core k) (s : Ranks (Fin n)) (A : Fin n → Finset (Core k))
    (x : Ticket) (h : Bucket n) (m : rebid j B z s A (byWidth j g) x h) :
    let y := Close.anchor j B z s.2 x
    (Reentry.Uniform2754.HighSource.history (onCore k ∘ A) h ∧ unfinished k n j g h y) ∧
      Guard (Event.terminal k ∘ h) (Event.terminal k y) := by
  obtain ⟨mem,hit⟩ := rebidApply s (byWidth j g) x h m
  refine ⟨⟨mem,?_⟩,?_⟩
  · have hh := hit.2
    unfold unfinished at hh
    rw [show Event.tapes k (activeBucket k B s h) = Event.tapes k h from congrArg pathsToTapes (activePath k B s h)] at hh
    exact hh
  · rw [← activeTerminal k B s h]
    exact hit.1.1.1.2
#print axioms rebidOpen
end OpenPacket
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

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

namespace SheetMass

open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}

open Forest Forest.Walk

variable {g : ℕ} {y : ℤ} {p : ℚ}

open Arrival
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census

theorem conditionalLeaf {j g : ℕ} (hi : j < 34)
    {H : Ticket → Prop} (visible : Exposed k (j+1) H)
    (G : Bucket n → Prop) (P : Ticket → Bucket n → Prop)
    (needed : ∀ x b, H x → P x b → (G b ∧ unfinished k n j g b x) ∧
       Guard (Event.terminal k ∘ b) (Event.terminal k x))
    (q : ℚ) (price : ∀ x, H x → probability (fun b => G b ∧ unfinished k n j g b x) ≤ q) :
    avg (fun x => if H x then probability (P x) else 0) ≤
      probability H * (q * leafFactor n (j+1)) := by
  let E := fun (b : Bucket n) (x : Ticket) => H x ∧ G b ∧ unfinished k n j g b x
  have seenE (b : Bucket n) : Exposed k (j+1) (E b) := by
    rintro a ha m x d ⟨h,v,y,xs,ys,e,l,w⟩
    refine ⟨visible a ha m x d h,v,y,xs,ys,?_,l,w⟩
    rw [frame_eq k (by omega) ha]
    exact e
  have cap (b : Bucket n) :
      probability (fun x => H x ∧ P x b) ≤ probability (E b) * leafFactor n (j+1) :=
    leaf b (seenE b) (by omega) (fun x e =>
      ⟨⟨e.1,(needed x b e.1 e.2).1⟩,(needed x b e.1 e.2).2⟩)
  have lhs (x : Ticket) : (if H x then probability (P x) else 0) =
      avg (fun b => Masks.ind (H x ∧ P x b)) := by
    by_cases h : H x
    · simp only [h,if_true,true_and,probability]
    simp [h,Masks.ind,avgConst]
  simp_rw [lhs]
  rw [swapAvg]
  refine le_trans (avgMono cap) ?_
  simp_rw [mul_comm (probability _),avgTimes]
  rw [mul_comm (leafFactor _ _),mul_right_comm q]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  unfold probability
  rw [swapAvg (fun b x => Masks.ind (E b x)),←avgTimes]
  apply avgMono
  intro x
  by_cases h : H x
  · simpa only [E,h,true_and,show Masks.ind True = 1 by simp [Masks.ind],mul_one,probability] using price x h
  simp [E,h,Masks.ind,avgConst]
#print axioms conditionalLeaf
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Paired.Forest (fixedCell patchCore)
open Reentry.Paired.Forest.Single.Native

namespace Close
open Reentry.Paired.Forest (patchCore)

def blend (k : Fin 3) (j B : ℕ) (a b : Ticket) :=
  anchor j B (draw k a).1 (draw k a).2.1 b

theorem blendSelf (k : Fin 3) (j B : ℕ) (x : Ticket) : blend k j B x x = x := by
  apply (draw k).injective
  simp only [blend,anchor,activeTicket,Equiv.apply_symm_apply,patchCore,ite_self]

theorem blendSwap (k : Fin 3) (j B : ℕ) (a b c d : Ticket) :
    blend k j B (blend k j B a b) (blend k j B c d) = blend k j B a d := by
  apply (draw k).injective
  simp only [blend,anchor,activeTicket,Equiv.apply_symm_apply,patchCore]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
  · funext i
    dsimp only
    split_ifs <;> rfl
  · funext i
    dsimp only
    split_ifs <;> rfl

theorem blendAnchor (j B : ℕ) (z : Core k) (s : Vector11) (x y : Ticket) :
    blend k j B (anchor j B z s x) y = anchor j B z s y := by
  apply (draw k).injective
  simp only [blend,anchor,activeTicket,Equiv.apply_symm_apply,patchCore]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
  · funext i
    dsimp only
    split_ifs <;> rfl
  · funext i
    dsimp only
    split_ifs <;> rfl

theorem exposedAnchor (j B : ℕ) (z : Core k) (s : Vector11) :
    Exposed k (j+1) (fun x => anchor j B z s x = x) := by
  intro a ha n x b h
  have same : Event.owner k (Wide.replace x a b) = Event.owner k x :=
    Fin.ext (congrArg (fun y : Fin 64 => y.val % Event.width k) (Wide.owner x a b))
  have h0 := congrArg (draw k) h
  simp only [anchor,activeTicket,Equiv.apply_symm_apply] at h0
  apply (draw k).injective
  simp only [anchor,activeTicket,Equiv.apply_symm_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ rfl)
  · change z.1 = Event.owner k (Wide.replace x a b)
    rw [same]
    exact congrArg Prod.fst (congrArg Prod.fst h0)
  · funext i
    change (if i.val < j+1 then z.2 i else Event.turn (Wide.replace x a b) i.val) =
      Event.turn (Wide.replace x a b) i.val
    split
    · rename_i hi
      rw [Wide.before x a b (by omega) (by omega)]
      have e := congrFun (congrArg Prod.snd (congrArg Prod.fst h0)) i
      simp only [patchCore,hi,if_true] at e
      exact e
    rfl
  · change (fun i => if i.val < B then s i else (Paths.splitRanks (Wide.replace x a b).2).1 i) =
      (Paths.splitRanks (Wide.replace x a b).2).1
    rw [Wide.ranks]
    exact congrArg Prod.fst (congrArg Prod.snd h0)
#print axioms exposedAnchor
end Close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.PrefixFiber
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Type} [Fintype X] [Nonempty X]
variable (mix : X → X → X)
    (self : ∀ x, mix x x = x)
    (swap : ∀ a b c d, mix (mix a b) (mix c d) = mix a d)
include self swap in
theorem product (F : X → ℚ) :
    avg F = avg (fun x => avg (fun y => F (mix x y))) := by
  have inv : Function.Involutive (fun w : X × X => (mix w.1 w.2,mix w.2 w.1)) := by
    rintro ⟨x,y⟩
    exact Prod.ext ((swap x y y x).trans (self x)) ((swap y x x y).trans (self y))
  have h := avgCongr inv.toPerm (fun x => F x.1)
  rw [avgProd,avgProd] at h
  simp only [avgConst] at h
  exact h

include self swap in
theorem weighted [DecidableEq X] (z : X) (F : X → ℚ) :
    avg (fun x => if mix z x = x then F x else 0) =
      avg (fun x => if mix z x = x then (1:ℚ) else 0) * avg (fun y => F (mix z y)) := by
  rw [product mix self swap (fun x => if mix z x = x then F x else 0)]
  have left (x y w : X) : mix (mix x y) w = mix x w := by
    simpa only [self] using swap x y w w
  have right (x y w : X) : mix x (mix y w) = mix x w := by
    simpa only [self] using swap x x y w
  rw [mul_comm,←avgTimes]
  apply congrArg avg
  funext x
  by_cases hx : mix z x = x
  · have e (y : X) : mix x y = mix z y := by
      exact (congrArg (fun t => mix t y) hx).symm.trans (left z x y)
    simp only [hx,if_true,mul_one,e,right]
  · have ne (y : X) : mix z (mix x y) ≠ mix x y := by
      intro h
      have u := congrArg (fun w => mix w x) h
      simp only [left,self] at u
      exact hx u
    simp only [ne,hx,if_false,avgConst,mul_zero]
#print axioms weighted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.PrefixFiber

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Paired.Forest (fixedCell patchCore)
open Reentry.Paired.Forest.Single.Native

namespace Close
open Reentry.Paired.Forest (patchCore)

open Reentry.Paired.Forest.PrefixFiber
private theorem positiveAt {X : Type} [Fintype X] [Nonempty X] (H : X → Prop)
    (a : X) (ha : H a) : 0 < probability H := by
    unfold probability avg
    apply div_pos
    · apply Finset.sum_pos'
      · intro x _; unfold Masks.ind; split <;> norm_num
      · exact ⟨a, mem_univ a, by simp [Masks.ind, ha]⟩
    · positivity

theorem condition (j B : ℕ) (z : Core k) (s : Vector11)
    (F : Ticket → ℚ) (q : ℚ)
    (bound : avg (fun x => if anchor j B z s x = x then F x else 0) ≤
      probability (fun x => anchor j B z s x = x) * q) :
    avg (fun x => F (anchor j B z s x)) ≤ q := by
  let a := anchor j B z s (Classical.arbitrary Ticket)
  let H := fun x => anchor j B z s x = x
  have ha : H a := by
    unfold H
    have e := blendSelf k j B a
    rw [show blend k j B a a = anchor j B z s a from blendAnchor ..] at e
    exact e
  have pos : 0 < probability H := positiveAt H a ha
  have e := Reentry.Paired.Forest.PrefixFiber.weighted (blend k j B) (blendSelf k j B) (blendSwap k j B) a F
  have ha' (x : Ticket) : blend k j B a x = anchor j B z s x := blendAnchor ..
  simp only [ha'] at e
  have eq : avg (fun x => if anchor j B z s x = x then (1:ℚ) else 0) = probability H := by
    unfold probability
    apply congrArg avg
    funext x
    unfold H Masks.ind
    split_ifs <;> rfl
  rw [eq] at e
  exact (mul_le_mul_iff_right₀ pos).mp (e.symm.le.trans bound)
#print axioms condition
end Close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Paired.Forest (fixedCell patchCore)
open Reentry.Paired.Forest.Single.Native

namespace OpenPacket
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open GapEdges
open LateCount
theorem conditionedOpen (j B g : ℕ) (hi : j < 34)
    (z : Core k) (s : Ranks (Fin n)) (A : Fin n → Finset (Core k))
    (q : ℚ)
    (price : ∀ x : Ticket, Paired.Forest.Prefix (j+1) (routeOf k z) (Event.path k x) →
      probability (fun h => Reentry.Uniform2754.HighSource.history (onCore k ∘ A) h ∧
          unfinished k n j g h x) ≤ q) :
    avg (fun x => probability (rebid j B z s A (byWidth j g) x)) ≤
      q * leafFactor n (j+1) := by
  let G := Reentry.Uniform2754.HighSource.history (onCore k ∘ A)
  let P := fun x h => (G h ∧ unfinished k n j g h x) ∧
    Guard (Event.terminal k ∘ h) (Event.terminal k x)
  refine le_trans (b := avg (fun x => probability (P (Close.anchor j B z s.2 x))))
    (avgMono fun x => probMono (fun h m => rebidOpen j B g z s A x h m)) ?_
  apply Close.condition j B z s.2 (fun x => probability (P x))
  let H := fun x => Close.anchor j B z s.2 x = x
  have pr : ∀ x, H x → probability (fun h => G h ∧ unfinished k n j g h x) ≤ q := by
    intro x h
    apply price
    have f := activePrefix (z:=z) j (by omega) (draw k x).1 B s.2 x
    change Paired.Forest.Prefix (j+1) (routeOf k z)
      (Event.path k (Close.anchor j B z s.2 x)) at f
    unfold H at h
    rw [h] at f
    exact f
  have out := SheetMass.conditionalLeaf (n:=n) (k:=k) (g:=g) (H:=H) hi
    (Close.exposedAnchor j B z s.2) G P (fun _ _ _ hx => hx) q pr
  refine le_trans (le_of_eq ?_) out
  apply congrArg avg
  funext x
  unfold H
  split_ifs <;> rfl
#print axioms conditionedOpen
end OpenPacket
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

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

namespace SheetMass

open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}

open Forest Forest.Walk

variable {g : ℕ} {y : ℤ} {p : ℚ}

open Arrival
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census

theorem populationPoint {j g : ℕ} (v : LateCount.Full.Population k n j x)
    (lo : 32 ≤ j) (hi : j < 34) (small : g ≤ 28)
    {L : Finset Boundary} (ok : captures k n j g (L.filter (listedBoundary n)))
    (W : ℚ) (V : ℕ → ℚ) (nn : 0 ≤ W) (pos : ∀ d, 0 ≤ V d)
    (up : ∀ d, v.price d ≤ W * V d) :
    probability (fun b => history v.H b ∧ unfinished k n j g b x) ≤
      W * ∑ u ∈ L, gapAmount g V u := by
  have h := priceAll ({()} : Finset Unit) (fun _ => v) (history v.H)
    lo hi (by exact_mod_cast small : (g:ℤ) ≤ 28) ok (fun b hb => ⟨(),mem_singleton_self _,hb⟩)
  simp only [sum_singleton] at h
  refine h.trans ?_
  rw [mul_sum]
  refine le_trans (sum_le_sum fun u hu => ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset (listedBoundary n) L) (fun u _ _ =>
      mul_nonneg nn (mul_nonneg (flaggedNN g u) (gapShiftNN g _ pos))))
  rw [costStencil]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (flaggedPrice g pos (mem_filter.mp hu).2) nn)
  unfold stencil
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  rw [mul_left_comm W]
  refine mul_le_mul_of_nonneg_left (up _) ?_
  unfold coefficient
  exact mul_nonneg (mul_nonneg (mul_nonneg (tileNN _ _) (by positivity))
    (by positivity)) (by positivity)
#print axioms populationPoint
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Paired.Forest (fixedCell patchCore)
open Reentry.Paired.Forest.Single.Native

namespace OpenPacket
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open GapEdges
open LateCount
open SheetMass

def initialWeight (k : Fin 3) (A : Fin n → Finset (Core k)) (f : Fin n → Paired.Status) :=
  probability (Reentry.Uniform2754.HighSource.history (onCore k ∘ A)) *
    ∏ a, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (f a) : ℚ)

def openingCost (j g : ℕ) (L : Finset Boundary) (V : (Fin n → Paired.Status) → ℕ → ℚ)
    (f : Fin n → Paired.Status) :=
  (∑ u ∈ L, gapAmount g (V f) u) * leafFactor n (j+1)

theorem openingCostNN (j g : ℕ) (L : Finset Boundary)
    {V : (Fin n → Paired.Status) → ℕ → ℚ} (pos : ∀ f d, 0 ≤ V f d)
    (f : Fin n → Paired.Status) : 0 ≤ openingCost j g L V f :=
  mul_nonneg (sum_nonneg fun u _ => mul_nonneg (flaggedNN g u) (gapShiftNN g _ (pos f)))
    (by unfold leafFactor; positivity)

theorem paidOpen (b : Fin 11) (c j g : ℕ) (eq : 4*b.val+c=j)
    (lo : 32 ≤ j) (hi : j < 34) (small : g ≤ 28)
    {L : Finset Boundary} (ok : captures k n j g (L.filter (listedBoundary n)))
    (V : (Fin n → Paired.Status) → ℕ → ℚ) (pos : ∀ f d, 0 ≤ V f d)
    (mom : ∀ (z : Core k) (A : Fin n → Finset (Core k)) (M : Fin n → ℚ)
        (f : Fin n → Paired.Status) (d : Fin n → ℤ) (i : Fin n)
        (packet : LivePacket k A (routeOf k z) j M f d i) (x : Ticket)
        (pre : Paired.Forest.Prefix (j+1) (routeOf k z) (Event.path k x)) (r : ℕ),
        (packet.population (by omega) pre).price r ≤ initialWeight k A f * V f r) :
    Reentry.Paired.Forest.Single.Native.Paid k n b c (byWidth j g) (openingCost j g L V) := by
  subst j
  intro z s A T M f d i packet sub
  refine coveredBill packet s _ sub _ (openingCostNN _ _ _ pos f) ?_
  let W := initialWeight k A f
  have nn : 0 ≤ W := mul_nonneg (probNN _) (prod_nonneg fun _ _ => by positivity)
  change _ ≤ W * ((∑ u ∈ L, gapAmount g (V f) u) * leafFactor n (4*b.val+c+1))
  rw [←mul_assoc]
  apply conditionedOpen _ _ _ hi
  intro x pre
  exact populationPoint (packet.population (by omega) pre) lo hi small ok W (V f) nn
    (pos f) (mom z A M f d i packet x pre)
#print axioms paidOpen
end OpenPacket
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Paired.Forest (fixedCell patchCore)
open Reentry.Paired.Forest.Single.Native

namespace OpenPacket
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open GapEdges
open LateCount
open SheetMass
variable {K : Type} [DecidableEq K]
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
theorem quoteNN (tag : Paired.Status → K) (f : Fin n → Paired.Status) (r : ℕ) :
    0 ≤ packetQuote k j tag f r := by
  unfold packetQuote orderedCost subsetCost
  refine mul_nonneg (by norm_num) (mul_nonneg (by positivity) ?_)
  refine sum_nonneg fun s _ => prod_nonneg fun a _ => ?_
  unfold packetPeak
  apply Finset.le_max'
  exact mem_insert_self ..
theorem paidPacket (b : Fin 11) (c j g : ℕ) (eq : 4*b.val+c=j)
    (lo : 32 ≤ j) (hi : j < 34) (small : g ≤ 28)
    {L : Finset Boundary} (ok : captures k n j g (L.filter (listedBoundary n)))
    (tag : Paired.Status → K) :
    Reentry.Paired.Forest.Single.Native.Paid k n b c (byWidth j g)
      (openingCost j g L (packetQuote k j tag)) := by
  refine paidOpen b c j g eq lo hi small ok _ (quoteNN tag) ?_
  intro z A M f d i packet x pre r
  exact packetMoment packet (by omega) pre tag r
#print axioms paidPacket
end OpenPacket
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
