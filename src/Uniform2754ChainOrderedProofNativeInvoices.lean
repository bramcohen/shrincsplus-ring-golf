import Uniform2754ChainOrderedProofNativeInteger
import Uniform2754ChainOrderedProofNativeDominates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered 

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}



variable {k : Fin 3} {p : Fin 44} {Y : Pay}


def integerBill (n U B : ℕ) (k : Fin 3) (p : Fin 44) (tag : Status → Census.Group) (L : List Census.Group) :=
  if p.val < 40 then
    ∑ m ∈ Census.terms p, Census.chargeNat U B k p (if p.val < 36 then 36 else 40) (m.val+3) tag L
  else ∑ r ∈ Icc 3 n, Census.chargeNat U B k p 44 r tag L

theorem integerBillLe {n U B : ℕ} {tag : Status → Census.Group} {L : List Census.Group}
    {Z : ℚ} (u0 : 0<U) (b0 : 0<B)
    (h : (integerBill n U B k p tag L : ℚ) ≤ ↑(B*U^L.length)*Z) :
    countBill n k p tag L ≤ Z := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<↑(B*U^L.length) by positivity)
  refine le_trans ?_ h
  unfold countBill integerBill
  split <;> rw [Finset.mul_sum,Nat.cast_sum] <;> exact sum_le_sum fun _ _ => Census.chargeLe ..

theorem integerCovers {U B : ℕ} {tag : Status → Census.Group} {change : Census.Group → Census.Group}
    (u0 : 0<U) (b0 : 0<B)
    (h : ∀ m a t (y : Fin n → Census.Group), Counts w (Single.projectedWindow w n a t m) y →
      ∃ L : List Census.Group, (L : Multiset Census.Group) = univ.val.map (change ∘ y) ∧
        (integerBill n U B k p tag L : ℚ) ≤ ↑(B*U^n)*Y m a t) :
    Covers n k p tag change w Y := by
  intro m a t y pos
  obtain ⟨L,eq,hL⟩ := h m a t y pos
  have len : L.length=n := by simpa using congrArg Multiset.card eq
  rw [←eq]
  exact integerBillLe u0 b0 (by rw [len];exact hL)

def invoiceOK (n U B : ℕ) (k : Fin 3) (p : Fin 44) (tag : Status → Census.Group)
    (C : Multiset Census.Group) (Z : ℚ) : Prop :=
  ∃ L : List Census.Group, (L : Multiset Census.Group)=C ∧
    (integerBill n U B k p tag L : ℚ) ≤ ↑(B*U^L.length)*Z

theorem invoiceLE {U B : ℕ} {tag : Status → Census.Group} {C : Multiset Census.Group} {Z : ℚ}
    (u0 : 0<U) (b0 : 0<B) (h : invoiceOK n U B k p tag C Z) :
    countBill n k p tag C ≤ Z := by
  obtain ⟨L,rfl,e⟩ := h
  exact integerBillLe u0 b0 e

theorem natGrouped {U B : ℕ} {merge : Bool} (u0 : 0<U) (b0 : 0<B)
    (h : ∀ m a r sizes tiers, Allowed w (Single.projectedWindow w n a r m) n sizes tiers →
      invoiceOK n U B k p (Census.grouped b.val merge) (hist merge sizes tiers) (Y m a r)) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.grouped b.val merge)) Y :=
  groupedPrices (fun m a r s t ok => invoiceLE u0 b0 (h m a r s t ok))

theorem natCollapsed {U B : ℕ} (u0 : 0<U) (b0 : 0<B)
    (h : ∀ m a t r, let v := Single.projectedWindow w n a t m
           r ≤ v.x+v.y+v.z+w.z → v.k+r ≤ n →
           invoiceOK n U B k p (Census.coarse b.val) (compressed n v.k r) (Y m a t)) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val)) Y :=
  dominatesCoarse (fun m a t r le cap => invoiceLE u0 b0 (h m a t r le cap))
#print axioms integerCovers
#print axioms natGrouped
#print axioms natCollapsed
open Census (Tick tick tickRun tickStep)

def Below (a b : Tick) : Prop := a.idle≤b.idle ∧ a.fresh≤b.fresh ∧ a.joins≤b.joins ∧ a.select≤b.select
def raise (a b : Tick) : Tick := ⟨max a.idle b.idle,max a.fresh b.fresh,max a.joins b.joins,max a.select b.select⟩

theorem belowSelf (a : Tick) : Below a a := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
theorem belowLeft (a b : Tick) : Below a (raise a b) := ⟨le_max_left ..,le_max_left ..,le_max_left ..,le_max_left ..⟩
theorem belowRight (a b : Tick) : Below b (raise a b) := ⟨le_max_right ..,le_max_right ..,le_max_right ..,le_max_right ..⟩

theorem tickLE {a b : Tick} {M N : ℕ → ℕ → ℕ → ℕ}
    (t : Below a b) (h : ∀ d c r, M d c r ≤ N d c r) (d c r : ℕ) :
    tickStep a M d c r ≤ tickStep b N d c r := by
  obtain ⟨ha,hb,hc,hd⟩ := t
  unfold tickStep
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul ha (h ..)) (Nat.mul_le_mul hb (h ..))) (Nat.mul_le_mul hc (h ..))) ?_
  split
  · exact le_rfl
  exact Nat.mul_le_mul hd (h ..)

theorem ticksLE {A B : List Tick} (T : ℕ → ℕ → ℕ)
    (h : List.Forall₂ Below A B) (d c r : ℕ) :
    tickRun T A d c r ≤ tickRun T B d c r := by
  induction h generalizing d c r with
  | nil => exact le_rfl
  | cons h _ ih => exact tickLE h ih d c r

def stripe (n k r : ℕ) : List Census.Group :=
  List.replicate k (5,1) ++ (List.replicate r (0,1) ++ List.replicate (n-k-r) (4,1))
theorem stripeLength {k r : ℕ} (p : k+r ≤ n) : (stripe n k r).length=n := by
  simp [stripe];omega

theorem stripeEq (n k r : ℕ) : (stripe n k r : Multiset Census.Group) = compressed n k r := by
  unfold stripe compressed
  rw [add_assoc,←Multiset.coe_add,←Multiset.coe_add]
  rfl

private theorem repLE {a b : Tick} (t : Below a b) (r : ℕ) :
    List.Forall₂ Below (List.replicate r a) (List.replicate r b) := by
  induction r with
  | zero => exact .nil
  | succ _ ih => rw [List.replicate_succ,List.replicate_succ];exact .cons t ih

private theorem catLE {A B C D : List Tick} (h : List.Forall₂ Below A B) (k : List.Forall₂ Below C D) :
    List.Forall₂ Below (A++C) (B++D) := by
  induction h with
  | nil => exact k
  | cons t _ ih => exact .cons t ih

theorem stripeLE {k r R : ℕ} (h : r≤R) (cap : k+R≤n)
    (f g : Census.Group → Tick) (own : ∀ a, Below (f a) (g a))
    (up : Below (f (4,1)) (g (0,1))) :
    List.Forall₂ Below ((stripe n k r).map f) ((stripe n k R).map g) := by
  simp only [stripe,List.map_append,List.map_replicate]
  refine catLE (repLE (own _) _) ?_
  have x : List.replicate (n-k-r) (f (4,1)) =
      List.replicate (R-r) (f (4,1)) ++ List.replicate (n-k-R) (f (4,1)) := by
    rw [←List.replicate_add];congr 1;omega
  have y : List.replicate R (g (0,1)) =
      List.replicate r (g (0,1)) ++ List.replicate (R-r) (g (0,1)) := by
    rw [←List.replicate_add];congr 1;omega
  rw [x,y,List.append_assoc]
  exact catLE (repLE (own _) _) (catLE (repLE up _) (repLE (own _) _))

def raised (f : Census.Group → Tick) (a : Census.Group) :=
  if a=(0,1) then raise (f a) (f (4,1)) else f a

def promoted (n U B : ℕ) (k : Fin 3) (p : Fin 44) (b : Fin 11) (s m c r : ℕ) :=
  tickRun (fun i j => ⌈(B:ℚ)*Census.coefficient p m i j⌉₊)
    ((stripe n c r).map (raised (tick U ∘ Census.ceilingRates k p.val s m (Census.coarse b.val)))) m 0 0

theorem promotedLE {U B c r R s m : ℕ} (h : r ≤ R) (cap : c+R≤n) :
    Census.chargeNat U B k p s m (Census.coarse b.val) (stripe n c r) ≤
      promoted n U B k p b s m c R := by
  apply ticksLE
  apply stripeLE h cap
  · intro a
    unfold raised
    split
    · exact belowLeft ..
    exact belowSelf ..
  simp only [raised,if_true]
  exact belowRight ..
def topBill (n U B : ℕ) (k : Fin 3) (p : Fin 44) (b : Fin 11) (c R : ℕ) :=
  if p.val < 40 then
    ∑ m ∈ Census.terms p, promoted n U B k p b (if p.val<36 then 36 else 40) (m.val+3) c R
  else ∑ r ∈ Icc 3 n, promoted n U B k p b 44 r c R

theorem topBillLE {U B c r R : ℕ} (h : r≤R) (cap : c+R≤n) :
    integerBill n U B k p (Census.coarse b.val) (stripe n c r) ≤ topBill n U B k p b c R := by
  unfold integerBill topBill
  split <;> exact sum_le_sum fun _ _ => promotedLE h cap

theorem natTop {U B : ℕ} (u0 : 0<U) (b0 : 0<B)
    (h : ∀ m a t, let v := Single.projectedWindow w n a t m
           let R := min (n-v.k) (v.x+v.y+v.z+w.z)
           v.k≤n → (topBill n U B k p b v.k R : ℚ) ≤ ↑(B*U^n)*Y m a t) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val)) Y := by
  apply natCollapsed u0 b0
  intro m a t r v le cap
  let R := min (n-v.k) (v.x+v.y+v.z+w.z)
  have hr : r≤R := by unfold R;omega
  have cp : v.k+R≤n := by unfold R;omega
  refine ⟨stripe n v.k r,stripeEq ..,?_⟩
  rw [stripeLength cap]
  apply le_trans _ (h m a t (show v.k≤n by omega))
  exact Nat.cast_le.mpr (topBillLE hr cp)
#print axioms natTop
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
