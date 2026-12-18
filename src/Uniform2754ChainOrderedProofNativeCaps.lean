import Uniform2754ChainOrderedProofNativePilot
import Uniform2754ChainOrderedProofNativeInvoices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census


open Reentry.Uniform2754.HighSource


open Reentry.Paired.Forest.Single.Prefix.Mixed.Ending (Below)

def coveredBy (u : ℕ) (x : Offer) (a : Rates) (q : Tick) : Prop :=
  (u:ℚ)*(a.selected/charge x) ≤ q.select ∧
  (u:ℚ)*(a.joins/charge x) ≤ q.joins ∧
  (u:ℚ)*(a.away/charge x) ≤ q.idle ∧
  (u:ℚ)*(a.away*a.fresh/charge x) ≤ q.fresh

instance (u : ℕ) (x : Offer) (a : Rates) (q : Tick) : Decidable (coveredBy u x a q) := by
  unfold coveredBy;infer_instance

theorem peakLE (k : Fin 3) (j s m u q : ℕ) (tag : Paired.Status → Group) (r : Group)
    (f : Rates → ℚ) (e : ∀ x∈menuAt j, tag x.1 = r →
      (u:ℚ)*(f (menuRate k j s m x)/charge x) ≤ q) :
    (u:ℚ)*peak k j s m tag r f ≤ q := by
  unfold peak
  dsimp only
  have h := Finset.max'_mem
    (insert (0:ℚ) (((menuAt j).filter fun x => tag x.1 = r).image
      fun x => f (menuRate k j s m x)/charge x)) (insert_nonempty ..)
  rcases mem_insert.mp h with eq | hh
  · rw [eq,mul_zero];positivity
  obtain ⟨x,hx,eq⟩ := mem_image.mp hh
  rw [←eq]
  exact e x (mem_filter.mp hx).1 (mem_filter.mp hx).2

theorem certify (k : Fin 3) (j s m u : ℕ) (tag : Paired.Status → Group) (C : Group → Tick)
    (e : ∀ x∈menuAt j, coveredBy u x (menuRate k j s m x) (C (tag x.1))) (r : Group) :
    Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Below (tick u (ceilingRates k j s m tag r)) (C r) := by
  have t (x : Offer) (h : x ∈ menuAt j) (q : tag x.1=r) :
      coveredBy u x (menuRate k j s m x) (C r) := q ▸ e x h
  unfold Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Below tick ceilingRates
  dsimp only
  refine ⟨Nat.ceil_le.mpr (peakLE _ _ _ _ _ _ _ _ _ fun x h q => (t x h q).2.2.1),
    Nat.ceil_le.mpr ?_,Nat.ceil_le.mpr (peakLE _ _ _ _ _ _ _ _ _ fun x h q => (t x h q).2.1),
    Nat.ceil_le.mpr (peakLE _ _ _ _ _ _ _ _ _ fun x h q => (t x h q).1)⟩
  by_cases h : peak k j s m tag r Rates.away=0
  · rw [h,zero_mul,mul_zero]; positivity
  rw [mul_div_cancel₀ _ h]
  exact peakLE _ _ _ _ _ _ _ _ _ fun x h q => (t x h q).2.2.2

def offerAt (r d : ℕ) (q : Bool) (w : ℕ) : Offer :=
  (.released ((r-1)/4) ((r-1)%4) d q,w)

def releasedOK (P : Offer → Prop) (r d : ℕ) (q : Bool) (w : ℕ) : Prop :=
  (w≤d ∧ (d=4 → (r-1)%4=0 → q=true)) → P (offerAt r d q w)
instance (P : Offer → Prop) [DecidablePred P] (r d : ℕ) (q : Bool) (w : ℕ) :
    Decidable (releasedOK P r d q w) := by unfold releasedOK;infer_instance

def rowOK (P : Offer → Prop) (r : ℕ) : Prop :=
  ∀ d ∈ ({1,2,4} : Finset ℕ), ∀ q : Bool, ∀ w ∈ Icc 1 4, releasedOK P r d q w
instance (P : Offer → Prop) [DecidablePred P] (r : ℕ) : Decidable (rowOK P r) := by
  unfold rowOK;infer_instance

theorem menuOK {P : Offer → Prop} (j : ℕ) (idle : P (.pending,0)) (live : P (.centered,0))
    (rows : ∀ r ∈ Icc 1 (j+1), rowOK P r) : ∀ x ∈ menuAt j, P x := by
  intro x hx
  rcases mem_insert.mp hx with rfl | rest
  · exact idle
  rcases mem_insert.mp rest with rfl | hits
  · exact live
  obtain ⟨⟨r,⟨d,q⟩,w⟩,m,rfl⟩ := mem_image.mp hits
  simp only [mem_filter,mem_product,slots,mem_range,mem_univ] at m
  exact rows r (mem_Icc.mpr ⟨m.1.1.2,by omega⟩) d m.1.2.1.1 q w m.1.2.2 m.2
#print axioms certify
#print axioms menuOK
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered 

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}



variable {k : Fin 3} {p : Fin 44} {Y : Pay}



set_option exponentiation.threshold 10000
set_option Elab.async false
set_option pp.maxSteps 500
namespace Pilot


def full : Census.Group → Census.Tick
  | (5,_) => ⟨2048,0,2048,0⟩
  | (2,1) => ⟨2049,8,1,2⟩
  | (2,2) => ⟨2050,8,2,4⟩
  | (2,_) => active
  | (1,1) => ⟨2048,16,0,2⟩
  | (1,2) => ⟨2048,16,0,0⟩
  | (1,_) => ⟨2048,16,0,8⟩
  | (0,_) => ⟨2048,16,0,0⟩
  | _ => ordinary

def inspect (x : Census.Offer) :=
  Census.coveredBy 2048 x (Census.menuRate 0 43 44 3 x) (full (Census.grouped 10 false x.1))
instance : DecidablePred inspect := by intro x;unfold inspect;infer_instance

set_option maxHeartbeats 25000000 in
theorem checked : ∀ x ∈ Census.menuAt 43, inspect x := by
  apply Census.menuOK (P:=inspect)
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem sourceCap (r : Census.Group) : Below
    (Census.tick 2048 (Census.ceilingRates 0 43 44 3 (Census.grouped 10 false) r))
    (full r) := Census.certify 0 43 44 3 2048 (Census.grouped 10 false) full checked r

theorem fineLE : Census.chargeNat 2048 (2^72) 0 43 44 3 (Census.grouped 10 false)
    [(2,4),(4,1),(4,1)] ≤ 8 * 0x11202f3e4d5c6b7a8a := by
  rw [←quickFine]
  unfold Census.chargeNat run
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply ticksLE
  exact .cons (sourceCap (2,4)) (.cons (sourceCap (4,1)) (.cons (sourceCap (4,1)) .nil))

def fallback (r : Census.Group) : Census.Tick :=
  if r.1 < 4 then promoted else full r

theorem simpleCap (r : Census.Group) : Below (full r) (fallback (collapse r)) := by
  rcases r with ⟨a,b⟩
  by_cases g : 4≤a
  · simp [collapse,fallback,Nat.not_lt.mpr g,belowSelf]
  have u : a≤3 := by omega
  have split : b=0 ∨ b=1 ∨ b=2 ∨ ∃ y, b=y+3 := by
    by_cases h : 3≤b
    · exact .inr (.inr (.inr ⟨b-3, by omega⟩))
    omega
  rcases split with rfl|rfl|rfl|⟨y,rfl⟩ <;> interval_cases a <;>
    simp [collapse,fallback,full,active,promoted,ordinary,Below]
theorem coarseChecked (x : Census.Offer) (h : x ∈ Census.menuAt 43) :
    Census.coveredBy 2048 x (Census.menuRate 0 43 44 3 x) (fallback (Census.coarse 10 x.1)) := by
  rw [collapseEq,Function.comp_apply]
  obtain ⟨ha,hb,hc,hd⟩ := checked x h
  obtain ⟨a,b,c,d⟩ := simpleCap (Census.grouped 10 false x.1)
  exact ⟨ha.trans (Nat.cast_le.mpr d),hb.trans (Nat.cast_le.mpr c),
    hc.trans (Nat.cast_le.mpr a),hd.trans (Nat.cast_le.mpr b)⟩

theorem allCap (r : Census.Group) : Below
    (Census.tick 2048 (Census.ceilingRates 0 43 44 3 (Census.coarse 10) r))
    (fallback r) := Census.certify 0 43 44 3 2048 (Census.coarse 10) fallback coarseChecked r

theorem coarseLE : Census.chargeNat 2048 (2^72) 0 43 44 3 (Census.coarse 10)
    [(0,1),(4,1),(4,1)] ≤ 8 * 0x11202f3e4d5c6b7a8a := by
  rw [←quickCoarse]
  unfold Census.chargeNat run
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply ticksLE
  exact .cons (allCap (0,1)) (.cons (allCap (4,1)) (.cons (allCap (4,1)) .nil))
#print axioms coarseLE

def due : ℚ := (8*0x11202f3e4d5c6b7a8a : ℚ)/(2^72*2048^3)

theorem quote3 {tag : Status → Census.Group} {L : List Census.Group}
    (h : Census.chargeNat 2048 (2^72) 0 43 44 3 tag L ≤ 8*0x11202f3e4d5c6b7a8a)
    (len : L.length=3) : countBill 3 0 43 tag L ≤ due := by
  apply integerBillLe (U:=2048) (B:=2^72) (by decide) (by decide)
  unfold integerBill
  rw [if_neg (by decide),Icc_self,Finset.sum_singleton,len]
  apply le_trans (Nat.cast_le.mpr h)
  norm_num [due]

theorem checkedFine : countBill 3 0 43 (Census.grouped 10 false)
    ([(2,4),(4,1),(4,1)] : List Census.Group) ≤ due := quote3 fineLE rfl

theorem checkedCoarse : countBill 3 0 43 (Census.coarse 10)
    (compressed 3 0 1) ≤ due := by
  rw [←stripeEq]
  exact quote3 (L:=stripe 3 0 1) coarseLE rfl
#print axioms checkedFine
#print axioms checkedCoarse

end Pilot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
