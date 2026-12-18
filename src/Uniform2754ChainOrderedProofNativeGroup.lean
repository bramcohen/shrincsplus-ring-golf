import Uniform2754ChainOrderedProofNativeCompare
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
#print axioms feasible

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
#print axioms dominates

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
#print axioms amountLe
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
