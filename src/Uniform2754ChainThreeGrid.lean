import Uniform2754ChainThreeContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix (Role)
open Coins.Account Coins.Account.CarrierPaid Coins.Account.CarrierAlign
open Coins.Account.CarrierEvent Coins.Account.CarrierEncode
namespace Project

open Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource
open Coins
open Rolling
open CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept


namespace Opening


open WordCount.Columns
open Coins.Account.Colors

variable {hj : j.val ≤ 27}

def labelSeeds (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (r : HeadBits j) (lit : Fin (n+1) → Bool)
    (i : Fin (n+1)) (x : WordCount.Columns.History j) :=
  let G := assign j s hj g k u p lit i
  ((G.restrict (safeCut hj) k u (fun y => y=x)).support (extend r)).filter
    (fun v => hits (alignedStart j) (extend r) v = G.hot)

def feeAt (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (r : HeadBits j) (lit : Fin (n+1) → Bool)
    (i : Fin (n+1)) (x : WordCount.Columns.History j) (l : Lane) :=
  let d := alignedStart j
  let S := labelSeeds s hj g k u p r lit i x
  let c := (assign j s hj g k u p lit i).account (extend r)
  Idle.debit S.card (resize d S c) d l (exactRate d S)

def litFor (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (lit : Fin (n+1) → Bool) :=
  fun i => (assign j s hj g k u p lit i).hot

def closing (n : ℕ) (j : Fin 44) (W : Price) (z : Census) :=
  (Colors.scale z:ℚ) * rolled (fun b => (binTable (n+1) (W b)).step b) (alignedStart j) z

def scalar (n : ℕ) (k : Fin 3) :=
  Load.unitCap k * (Fintype.card Directions *
    ((OwnerCode.copies k:ℚ)^(n+1)*Fintype.card (Leftovers (n+1))) / Fintype.card Ticket) /
    Fintype.card (Bucket (n+1))

theorem factorEq (g : Fin 3 ↪ Fin n) (k : Fin 3) (p : Atom n) (z : Profile n j) :
    factor j g k p z =
      scalar n k * WordCount.Columns.value (WordCount.Columns.allWords j g p.1.val univ.toList) z.traces := by
  rw [allEq,factor,scalar]
  simp only [Nat.cast_mul,Nat.cast_pow]
  ring

def contracted (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (r : HeadBits j) (lit : Fin (n+1) → Bool)
    (R : Fin (n+1) → Finset (WordCount.Columns.History j)) (W : Price) :=
  scalar n k * foldColumns (WordCount.Columns.allWords j g p.1.val univ.toList) R
    (litFor s hj g k u p lit) (feeAt s hj g k u p r lit) (closing n j W)

theorem contractedEq (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (r : HeadBits j) (lit : Fin (n+1) → Bool)
    (R : Fin (n+1) → Finset (WordCount.Columns.History j)) (W : Price) :
    (∑ x∈Fintype.piFinset R, costAt ⟨u,lit,x⟩ s hj g k p W r * factor j g k p ⟨u,lit,x⟩) =
      contracted s hj g k u p r lit R W := by
  rw [contracted,←foldColumnsEq,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [factorEq,mul_comm, mul_assoc]
  rfl

#print axioms contractedEq

/-- Possible local traces, indexed by a single seed. -/
def localRows (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (r : HeadBits j) (lit : Fin (n+1) → Bool)
    (i : Fin (n+1)) : Finset (WordCount.Columns.History j) :=
  (univ.image fun x : Seed => recordView k u (extend r) x (alignedStart j)).filter
    fun v => (labelSeeds s hj g k u p r lit i v).Nonempty

theorem localIff (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (r : HeadBits j) (lit : Fin (n+1) → Bool)
    (i : Fin (n+1)) (v : WordCount.Columns.History j) :
    v ∈ localRows s hj g k u p r lit i ↔ (labelSeeds s hj g k u p r lit i v).Nonempty := by
  rw [localRows,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨x,hx⟩
  refine mem_image.mpr ⟨x,mem_univ _,?_⟩
  let _ : DecidableEq (Trace (alignedStart j)) := fun _ _ => Classical.propDecidable _
  have found := (mem_filter.mp (mem_filter.mp hx).1).2
  exact found

def choicesAt (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) :=
  (univ : Finset (Fin 64 × (Fin (n+1) → Bool))).filter
    fun a => a.2 = litFor s hj g k a.1 p a.2

def grid (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (r : HeadBits j) :=
  (choicesAt s hj g k p).sigma fun a =>
    Fintype.piFinset (localRows s hj g k a.1 p r a.2)

abbrev Index (n : ℕ) (j : Fin 44) :=
  Σ _ : Fin 64 × (Fin (n+1) → Bool), Fin (n+1) → WordCount.Columns.History j

def unpack (a : Index n j) : Profile n j := ⟨a.1.1,a.1.2,a.2⟩

theorem inGrid (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (r : HeadBits j) (a : Index n j) :
    a ∈ grid s hj g k p r ↔
    present s hj g k p r (unpack a) ∧ (unpack a).lit = ((unpack a).pool s hj g k p).hot := by
  rw [grid,mem_sigma,choicesAt,mem_filter,and_iff_right (mem_univ _),Fintype.mem_piFinset]
  simp only [localIff]
  rw [and_comm]
  rfl

def gridSum (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (r : HeadBits j) (W : Price) :=
  ∑ a∈choicesAt s hj g k p,
    contracted s hj g k a.1 p r a.2 (localRows s hj g k a.1 p r a.2) W

theorem gridEq (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (r : HeadBits j) (W : Price) :
    (∑ z∈reachableRows s hj g k p r, costAt z s hj g k p W r * factor j g k p z) =
      gridSum s hj g k p r W := by
  let G := grid s hj g k p r
  let F := fun a : Index n j => costAt (unpack a) s hj g k p W r * factor j g k p (unpack a)
  let good := fun a : Index n j => ((unpack a).pool s hj g k p).codes.Nonempty
  trans ∑ a∈G.filter good,F a
  · refine sum_bij' (fun z _ => ⟨(z.owner,z.lit),z.traces⟩) (fun a _ => unpack a) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    · intro z hz
      obtain ⟨v,h,c⟩ := (rowsIff s hj g k p r z).mp hz
      exact mem_filter.mpr ⟨(inGrid ..).mpr ⟨v,h⟩,c⟩
    intro a ha
    obtain ⟨v,h⟩ := mem_filter.mp ha
    have q := (inGrid s hj g k p r a).mp v
    exact (rowsIff ..).mpr ⟨q.1,q.2,h⟩
  trans ∑ a∈G,F a
  · apply sum_subset (filter_subset _ _)
    intro a ha no
    have zero : ((unpack a).pool s hj g k p).codes.card = 0 :=
      card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun h => no (mem_filter.mpr ⟨ha,h⟩)))
    rw [WordCount.profileCodes] at zero
    simp only [F,factor,zero,Nat.cast_zero,mul_zero,zero_div]
  unfold G grid
  rw [sum_sigma]
  exact sum_congr rfl fun a _ => contractedEq s hj g k a.1 p r a.2 _ W

theorem compactCharge (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (W : Price) :
    charge s hj g k p W = avg (fun r => gridSum s hj g k p r W) :=
  congrArg avg (funext fun r => gridEq s hj g k p r W)

#print axioms compactCharge

/-- A separate majorant is allowed per target prefix and grant atom. -/
abbrev Caps := ∀ i : Fin 25, ∀ j : Fin 44, Fin 3 → Fin 3 →
  Atom (i.val+4) → HeadBits j → ℚ

def subtotal (U : Caps) (i : Fin 25) (j : Fin 44) (k : Fin 3) (h : active j k) :=
  weight i k * ((i.val+4).descFactorial 3 * ∑ s : Fin 3, ∑ p : Atom (i.val+4),
    cost j s h.1.2 k p * (if eligible j s (roles i) k p then avg (U i j k s p) else 0))

def overrun (U : Caps) (i : Fin 25) (j : Fin 44) (k : Fin 3) :=
  if h : active j k then max 0 (subtotal U i j k h - tripleCell i j k) else 0

theorem byGrid (M : Menus) (U : Caps)
    (cap : ∀ i j k (h : active j k) s p, eligible j s (roles i) k p →
      ∀ r, gridSum s h.1.2 (roles i) k p r (M i j k h s).table ≤ U i j k s p r)
    (bound : ∀ i, (∑ j, ∑ k, overrun U i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    totalCost tripleRows ≤ (Prices.targets exactRows).three := by
  apply byMenus M
  intro i
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_) (bound i)
  unfold excess overrun
  split
  next h =>
    apply max_le_max le_rfl
    refine sub_le_sub ?_ le_rfl
    unfold cell subtotal
    apply mul_le_mul_of_nonneg_left _ (by unfold weight Load.commonPrice Load.common;positivity)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine sum_le_sum fun s _ => sum_le_sum fun p _ => ?_
    apply mul_le_mul_of_nonneg_left _ (costNN ..)
    split
    next ok =>
      rw [compactCharge]
      exact avgMono (cap i j k h s p ok)
    exact le_rfl
  exact le_rfl

#print axioms byGrid

end Opening
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
