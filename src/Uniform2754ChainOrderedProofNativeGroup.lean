import Uniform2754ChainOrderedProofCensus
import Uniform2754ChainOrderedProofNativeRebid
import Uniform2754ChainOrderedProofCoefficient
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)
variable {A : Fin n → Finset (Core k)} {w : Path} {M : Fin n → ℚ}
   {g : Fin n → Paired.Status} {d : Fin n → ℤ} {inner : Fin n}
   (packet : LivePacket k A w j M g d inner) (hj : j<44)
   (pre : Paired.Forest.Prefix (j+1) w (Event.path k x))

def distance (s : Paired.Status) (d : ℤ) : ℕ :=
  match s with
  | .released .. => d.natAbs
  | _ => 0

set_option linter.unusedSimpArgs false
theorem actualPhysical (i : Fin n) (s m : ℕ)
    (range : s=36 ∨ s=40 ∨ s=44) :
    actualEntry s m (packet.population hj pre) i =
    form k j (atTime (j+1) (g i)) (distance (g i) (d i)) s m := by
  let v := packet.population hj pre
  have U : i ∈ v.U ↔ g i=.pending := by change i ∈ free g ↔ _; simp [free]
  have C : i ∈ v.C ↔ g i=.centered := by change i ∈ live g ↔ _; simp [live]
  have R : i ∈ v.R ↔ ¬(g i=.pending ∨ g i=.centered) := by
    change i ∈ (v.U ∪ v.C)ᶜ ↔ _
    simp only [mem_compl,mem_union,U,C]
  have D : v.d i=d i := rfl
  have T : v.r i=atTime (j+1) (g i) := rfl
  change actualEntry s m v i=_
  cases e : g i with
  | pending =>
    rcases range with rfl|rfl|rfl <;>
      simp [actualEntry,active,rates,spareRate,ratePer,ready,begins,Population.unit,
        Population.base,datedRate,dated,priorFee,cutoff,premium,form,
        Fourth.Batch40.fourRates,Fourth.Batch40.plainRate,Fourth.Batch40.premium,
        Fourth.Batch40.canJoin,Close.rates44,Close.liftRate,Close.lateReady,U,C,R,T,e,atTime,distance]
  | centered =>
    rcases range with rfl|rfl|rfl <;>
      simp [actualEntry,active,rates,spareRate,ratePer,ready,begins,Population.unit,
        Population.base,datedRate,dated,priorFee,cutoff,premium,form,
        Fourth.Batch40.fourRates,Fourth.Batch40.plainRate,Fourth.Batch40.premium,
        Fourth.Batch40.canJoin,Close.rates44,Close.liftRate,Close.lateReady,U,C,R,T,e,atTime,distance]
  | released a t r f =>
    have nd : d i ≠ 0 := (packet.priced i _ _ _ _ e).1
    have absEq : |d i|.natAbs=(d i).natAbs := by rw [←Int.natCast_natAbs,Int.natAbs_natCast]
    have ne : (d i).natAbs ≠ 0 := by omega
    rcases range with rfl|rfl|rfl <;>
      simp [actualEntry,active,rates,spareRate,ratePer,ready,begins,Population.unit,
        Population.base,datedRate,dated,priorFee,cutoff,premium,form,
        Fourth.Batch40.fourRates,Fourth.Batch40.plainRate,Fourth.Batch40.premium,
        Fourth.Batch40.canJoin,Close.rates44,Close.liftRate,Close.lateReady,U,C,R,T,D,e,atTime,distance,nd,ne,absEq]

def nativeEntries (k : Fin 3) (j s m : ℕ) (g : Fin n → Paired.Status) (d : Fin n → ℤ) :=
  univ.val.map fun i => form k j (atTime (j+1) (g i)) (distance (g i) (d i)) s m

theorem nativeEq (s m : ℕ) (h : s=36 ∨ s=40 ∨ s=44) :
    picked s m (packet.population hj pre) = nativeEntries k j s m g d := by
  unfold picked nativeEntries
  rw [show actualEntry s m (packet.population hj pre) =
     fun i => form k j (atTime (j+1) (g i)) (distance (g i) (d i)) s m
     from funext (fun i => actualPhysical packet hj pre i s m h)]

variable (p : Fin 44)
theorem at36Eq (m : Fin 9) (v : Population k n p.val x) :
    cohort p m v = picked 36 (m.val+3) v := by rfl

theorem at40Eq (m : Fin 9) (v : Population k n p.val x) :
    Fourth.cohort40 p m v = picked 40 (m.val+3) v := by rfl

theorem at44Eq (m : ℕ) (v : Population k n p.val x) :
    Close.cohort44 p m v = picked 44 m v := by rfl
end Census
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)

open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
structure Beats (a b : Rates) (u : ℚ) : Prop where
  sel : a.selected ≤ u*b.selected
  live : a.joins ≤ u*b.joins
  idle : a.away ≤ u*b.away
  get : a.away*a.fresh ≤ u*(b.away*b.fresh)

theorem nextCompare {a b : Rates} {u t : ℚ} (c : Beats a b u) (p : Nonnegative a)
    {M N : Matrix3} (h : NN N) (tp : 0≤t) (q : ∀ d i j, M d i j ≤ t*N d i j)
    (d i j : ℕ) : addEntry a M d i j ≤ (u*t)*addEntry b N d i j := by
  have z {r s : ℚ} (nr : 0≤r) (le : r≤u*s) (d i j : ℕ) :
      r*M d i j ≤ u*t*(s*N d i j) := by
    refine (mul_le_mul_of_nonneg_left (q d i j) nr).trans ?_
    refine (mul_le_mul_of_nonneg_right le (mul_nonneg tp (h ..))).trans_eq ?_
    ring
  unfold addEntry
  rw [mul_add a.away,←mul_assoc a.away,mul_add b.away,←mul_assoc b.away]
  simp only [mul_add (u*t)]
  refine add_le_add (add_le_add (add_le_add (z p.away c.idle ..)
    (z (mul_nonneg p.away p.fresh) c.get ..)) (z p.live c.live ..)) ?_
  split
  · simp
  exact z p.sel c.sel ..

theorem evalNN (F : ℕ → ℕ → ℚ) (ff : ∀ i j,0 ≤ F i j) {B : Multiset Rates}
    (q : ∀ x∈B, Nonnegative x) : NN (evaluate B F) := by
  induction B using Multiset.induction_on with
  | empty =>
    intro d i j
    by_cases h : d=0 <;> simp [evaluate,h,ff]
  | @cons a b ih =>
    rw [show evaluate (a ::ₘ b) F=addEntry a (evaluate b F) by simp [evaluate]]
    exact addNN (ih (fun y m => q y (Multiset.mem_cons_of_mem m))) (q a (by simp))

theorem compareFold {I : Type} [DecidableEq I] (H : Finset I) (a b : I → Rates) (u : I → ℚ)
    (pn : ∀ i,Nonnegative (a i)) (qn : ∀ i,Nonnegative (b i)) (un : ∀ i,0≤u i)
    (c : ∀ i, Beats (a i) (b i) (u i)) (F : ℕ → ℕ → ℚ) (ff : ∀ i j,0≤F i j)
    (d i j : ℕ) :
    evaluate (H.val.map a) F d i j ≤ (∏ t∈H,u t)*evaluate (H.val.map b) F d i j := by
  induction H using Finset.induction_on generalizing d i j with
  | empty => simp
  | @insert l H m ih =>
    have nn : NN (evaluate (H.val.map b) F) := evalNN F ff (by
      intro z e;obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp e;exact qn r)
    rw [prod_insert m,Finset.insert_val_of_notMem m,Multiset.map_cons,Multiset.map_cons]
    have step (r : Rates) (s : Multiset Rates) :
        evaluate (r ::ₘ s) F=addEntry r (evaluate s F) := by simp [evaluate]
    rw [step,step]
    exact nextCompare (c l) (pn l) nn (prod_nonneg fun t _ => un t) ih d i j

def line (p : Fin 44) (d : ℕ) (V : Multiset Rates) :=
  evaluate V (coefficient p d) d 0 0

theorem earlyLine (p : Fin 44) (hi : p.val<36) (m : Fin 9) (B : Multiset Rates) :
    line p (m.val+3) B=basket p m B := by
  unfold line coefficient
  simp only [hi,if_true]
  exact linearEval _ (fun g => ((m.val+3).factorial:ℚ)*generationFactor p g) (carrierEnd p) B _ _ _

theorem middleLine (p : Fin 44) (lo : 36≤p.val) (hi : p.val<40) (m : Fin 9) (B : Multiset Rates) :
    line p (m.val+3) B=Fourth.basket40 p m B := by
  unfold line coefficient
  simp only [show ¬p.val<36 by omega,hi,if_false,if_true]
  exact linearEval _ (fun _ => ((m.val+3).factorial:ℚ)) (Fourth.ending p) B _ _ _

theorem lateLine (p : Fin 44) (lo : 40≤p.val) (d : ℕ) (B : Multiset Rates) :
    line p d B=Close.basket44 p d B := by
  unfold line coefficient
  simp only [show ¬p.val<40 by omega,show ¬p.val<36 by omega,if_false]
  exact linearEval _ (fun g : List Tile => (d.factorial:ℚ)*Reentry.Uniform2754.HighSource.sizeFactor g.length)
    (Close.ending p) B _ _ _
end Census
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket)

abbrev Group := ℕ × ℕ

/-- Age classes 0,1,2,3 are the four recent blocks, 4 is free and 5 is centered. -/
def grouped (b : ℕ) (merge : Bool) (s : Paired.Status) : Group :=
  match s with
  | .pending => (4,1)
  | .centered => (5,1)
  | .released a _ rad m =>
    let r := min 4 (b-a)
    if r=4 then (4,1)
    else (if merge then min 2 r else r,Paired.premium rad m)

def coarse (b : ℕ) (s : Paired.Status) : Group :=
  let v := grouped b true s
  if v.1 < 4 then (0,1) else v

abbrev Offer := Paired.Status × ℕ
def slots (j : ℕ) := (range (j+1)).filter (fun r => 0<r)

def menuAt (j : ℕ) : Finset Offer :=
  insert (.pending,0) (insert (.centered,0)
    (((slots (j+1)) ×ˢ ((({1,2,4}: Finset ℕ) ×ˢ (univ : Finset Bool)) ×ˢ Icc 1 4)).filter
      (fun v => v.2.2 ≤ v.2.1.1 ∧ (v.2.1.1=4 → (v.1-1)%4=0 → v.2.1.2=true)) |>.image
      fun v => (.released ((v.1-1)/4) ((v.1-1)%4) v.2.1.1 v.2.1.2, v.2.2)))

variable {A : Fin n → Finset (Core k)} {w : Path} {M : Fin n → ℚ}
   {g : Fin n → Paired.Status} {d : Fin n → ℤ} {inner : Fin n}

theorem feasible (packet : LivePacket k A w j M g d inner) (i : Fin n) :
    (g i,distance (g i) (d i)) ∈ menuAt j ∧ 0 < Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g i) := by
  cases e : g i with
  | pending => simp [distance,menuAt,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit]
  | centered => simp [distance,menuAt,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit]
  | released a t r m =>
    obtain ⟨ht,lim,⟨rad,ok⟩,_⟩ := (packet.stage i).freed a t r m e
    obtain ⟨nd,lo,hi,_⟩ := packet.priced i a t r m e
    constructor
    · apply mem_insert_of_mem
      apply mem_insert_of_mem
      apply mem_image.mpr
      refine ⟨(4*a+t+1,(r,m),(d i).natAbs),?_,?_⟩
      · simp only [mem_filter,slots,mem_product,mem_range,mem_insert,mem_singleton,mem_univ,
          mem_Icc,Nat.add_sub_cancel]
        have mt : (4*a+t)%4=t := by omega
        rw [mt]
        exact ⟨⟨⟨by omega,by omega⟩,⟨rad,trivial⟩,by omega,by omega⟩,by omega,ok⟩
      · simp only [Nat.add_sub_cancel,distance,show (4*a+t)%4=t by omega,show (4*a+t)/4=a by omega]
    simp only [Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit,prepaid]
    split <;> omega

variable {K : Type} [DecidableEq K]

def menuRate (k : Fin 3) (j s m : ℕ) (a : Offer) :=
  form k j (atTime (j+1) a.1) a.2 s m

def charge (a : Offer) := (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit a.1:ℚ)

def peak (k : Fin 3) (j s m : ℕ) (tag : Paired.Status → K) (r : K) (f : Rates → ℚ) : ℚ :=
  let S : Finset ℚ := ((menuAt j).filter fun a : Offer => tag a.1 = r).image
    (fun a : Offer => f (menuRate k j s m a) / charge a)
  (insert 0 S).max' (insert_nonempty ..)

def ceilingRates (k : Fin 3) (j s m : ℕ) (tag : Paired.Status → K) (r : K) : Rates :=
  let h := peak k j s m tag r
  ⟨h Rates.selected,h Rates.joins,h Rates.away,h (fun a => a.away*a.fresh) / h Rates.away⟩

theorem peakPos (k : Fin 3) (j s m : ℕ) (tag : Paired.Status → K) (r : K) (f : Rates → ℚ) :
    0 ≤ peak k j s m tag r f := by
  unfold peak
  exact Finset.le_max' _ _ (mem_insert_self ..)

theorem ratePos (k : Fin 3) (j s m : ℕ) (tag : Paired.Status → K) (r : K) :
    Nonnegative (ceilingRates k j s m tag r) :=
  ⟨peakPos k j s m tag r Rates.selected,peakPos k j s m tag r Rates.joins,
   peakPos k j s m tag r Rates.away,div_nonneg (peakPos k j s m tag r (fun a => a.away*a.fresh)) (peakPos k j s m tag r Rates.away)⟩

theorem dominates (k : Fin 3) (j s m : ℕ) (tag : Paired.Status → K) (a : Offer)
    (h : a ∈ menuAt j) (u : 0<charge a) :
    Beats (menuRate k j s m a) (ceilingRates k j s m tag (tag a.1)) (charge a) := by
  let P := peak k j s m tag (tag a.1)
  let A := menuRate k j s m a
  have e (f : Rates → ℚ) : f A ≤ charge a*P f := by
    rw [mul_comm,←div_le_iff₀ u]
    unfold P peak
    apply Finset.le_max'
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  refine ⟨e Rates.selected,e Rates.joins,e Rates.away,?_⟩
  change A.away*A.fresh ≤ charge a * (P Rates.away * (P (fun a => a.away*a.fresh) / P Rates.away))
  by_cases z : P Rates.away = 0
  · have t := e Rates.away
    rw [z,mul_zero] at t
    have nn : Nonnegative A := formNN k j (atTime (j+1) a.1) a.2 s m
    have a0 := le_antisymm t nn.away
    rw [a0,z,zero_mul,zero_mul,mul_zero]
  rw [mul_div_cancel₀ _ z]
  exact e (fun r => r.away*r.fresh)

def groups (tag : Paired.Status → K) (g : Fin n → Paired.Status) :=
  univ.val.map (tag ∘ g)

def amount (k : Fin 3) (p : Fin 44) (s m : ℕ) (tag : Paired.Status → K) (C : Multiset K) :=
  line p m (C.map (ceilingRates k p.val s m tag))

theorem amountNN (k : Fin 3) (p : Fin 44) (s m : ℕ) (tag : Paired.Status → K) (C : Multiset K) :
    0 ≤ amount k p s m tag C := by
  have h : ∀ a ∈ C.map (ceilingRates k p.val s m tag), Nonnegative a := by
    intro a e
    obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp e
    exact ratePos ..
  exact evalNN _ (coefficientNN p m) h m 0 0

theorem amountLe (p : Fin 44) (s m : ℕ) (tag : Paired.Status → K)
    (packet : LivePacket k A w p.val M g d inner)
    (pre : Paired.Forest.Prefix (p.val+1) w (Event.path k x))
    (range : s=36 ∨ s=40 ∨ s=44) :
    line p m (picked s m (packet.population p.isLt pre)) ≤
      (∏ i, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g i):ℚ))*amount k p s m tag (groups tag g) := by
  rw [nativeEq packet p.isLt pre s m range,amount,groups,Multiset.map_map]
  let a i : Offer := (g i,distance (g i) (d i))
  have nn (i) : 0 < charge (a i) := Nat.cast_pos.mpr (feasible packet i).2
  exact compareFold (univ : Finset (Fin n)) (fun i => menuRate k p.val s m (a i))
    (fun i => ceilingRates k p.val s m tag (tag (g i))) (fun i => charge (a i))
    (fun _ => formNN ..) (fun _ => ratePos ..) (fun i => (nn i).le)
    (fun i => dominates _ _ _ _ tag _ (feasible packet i).1 (nn i))
    (coefficient p m) (coefficientNN p m) m 0 0
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
