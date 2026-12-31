import Uniform2752ChainPeak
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
set_option autoImplicit false

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (credit)
set_option maxHeartbeats 4000000

def modeTag (j : ℕ) : Option Bool → Paired.Status → Group
  | none => coarse (j/4)
  | some m => grouped (j/4) m

def collapseAt (j t : ℕ) (mode : Option Bool) : Bool :=
  mode.isNone || min 4 (j/4 - (t-1)/4) == 4

abbrev PairChoice := ℕ × Bool

def choicesAt (flat zero : Bool) (d : ℕ) : Finset PairChoice :=
  if flat then {(4,true)} else
    if d = 1 then {(4,true),(2,true),(1,false)} else
    if d = 2 then {(4,true),(2,true),(2,false)} else
    if zero then {(4,true)} else {(4,true),(4,false)}

def compatible (flat : Bool) (a b : PairChoice) : Prop :=
  flat = true ∨ Paired.premium a.1 a.2 = Paired.premium b.1 b.2

private theorem valid_choices : ∀ flat zero : Bool, ∀ d : Fin 5, 1 ≤ d.val →
    ∀ a ∈ choicesAt flat zero d.val,
      ((a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 4) ∧ d.val ≤ a.1 ∧
       (a.1 = 4 → zero = true → a.2 = true)) ∧
      ∀ b ∈ choicesAt flat zero d.val,
        (flat = true ∨ Paired.premium a.1 a.2 = Paired.premium b.1 b.2) →
        prepaid a.1 a.2 = prepaid b.1 b.2 := by decide +kernel

private theorem covers_choices : ∀ flat zero : Bool, ∀ d r : Fin 5, ∀ m : Bool,
    1 ≤ d.val → (r.val = 1 ∨ r.val = 2 ∨ r.val = 4) → d.val ≤ r.val →
    (r.val = 4 → zero = true → m = true) →
    ∃ a ∈ choicesAt flat zero d.val,
      (flat = true ∨ Paired.premium a.1 a.2 = Paired.premium r.val m) ∧
      prepaid a.1 a.2 ≤ prepaid r.val m := by decide +kernel

def releaseAt (t d : ℕ) (a : PairChoice) : Offer :=
  (.released ((t-1)/4) ((t-1)%4) a.1 a.2, d)

def picks (j : ℕ) (mode : Option Bool) (t d : ℕ) :=
  choicesAt (collapseAt j t mode) ((t-1)%4 == 0) d

def directMenu (j : ℕ) (mode : Option Bool) : Finset Offer :=
  insert (.pending,0) (insert (.centered,0)
    ((slots (j+1)).biUnion fun t => (Icc 1 4).biUnion fun d =>
      (picks j mode t d).image (releaseAt t d)))

private theorem tags (j t d : ℕ) (mode : Option Bool) (a b : PairChoice) :
    modeTag j mode (releaseAt t d a).1 = modeTag j mode (releaseAt t d b).1 ↔
      compatible (collapseAt j t mode) a b := by
  cases mode with
  | none =>
    simp only [releaseAt, modeTag, coarse, grouped, compatible, collapseAt, Option.isNone,
      Bool.true_or, true_or, iff_true]
    split
    · rfl
    · rw [if_pos (by dsimp; omega), if_pos (by dsimp; omega)]
  | some m =>
    by_cases h : min 4 (j/4 - (t-1)/4) = 4 <;>
      simp [releaseAt, modeTag, grouped, compatible, collapseAt, h]

private theorem release_time (j t d : ℕ) (a : PairChoice) (ht : t ∈ slots (j+1)) :
    atTime (j+1) (releaseAt t d a).1 = t := by
  have := (mem_filter.mp ht).2
  simp only [releaseAt, atTime]
  omega

private theorem direct_picked {mode : Option Bool} {t d : ℕ} {a : PairChoice}
    (ht : t ∈ slots (j+1)) (hd : d ∈ Icc 1 4) (ha : a ∈ picks j mode t d) :
    releaseAt t d a ∈ directMenu j mode := by
  exact mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr
    ⟨t, ht, mem_biUnion.mpr ⟨d, hd, mem_image.mpr ⟨a, ha, rfl⟩⟩⟩))

private theorem direct_sub (j : ℕ) (mode : Option Bool) :
    directMenu j mode ⊆ menuAt j := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_insert_self ..
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_insert_of_mem (mem_insert_self ..)
  obtain ⟨t,ht,hx⟩ := mem_biUnion.mp hx
  obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
  obtain ⟨⟨r,m⟩,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp hd
  have h := (valid_choices (collapseAt j t mode) ((t-1)%4 == 0) ⟨d,by omega⟩ lo (r,m) ha).1
  refine mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨(t,(r,m),d), ?_, rfl⟩))
  simp only [mem_filter, mem_product, mem_insert, mem_singleton, mem_univ, ht, hd, true_and,
    and_true]
  simpa only [beq_iff_eq] using h

private theorem direct_cover (j : ℕ) (mode : Option Bool) (x : Offer) (hx : x ∈ menuAt j) :
    ∃ y ∈ directMenu j mode, sameOffer j (modeTag j mode) y =
      sameOffer j (modeTag j mode) x ∧ charge y ≤ charge x := by
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨_, mem_insert_self .., rfl, le_rfl⟩
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨_, mem_insert_of_mem (mem_insert_self ..), rfl, le_rfl⟩
  obtain ⟨⟨t,⟨r,m⟩,d⟩,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨prod,le,slot⟩ := mem_filter.mp hv
  obtain ⟨ht,rest⟩ := mem_product.mp prod
  obtain ⟨rm,hd⟩ := mem_product.mp rest
  have hr : r = 1 ∨ r = 2 ∨ r = 4 := by
    simpa only [mem_insert, mem_singleton] using (mem_product.mp rm).1
  obtain ⟨lo,hi⟩ := mem_Icc.mp hd
  change 1 ≤ d at lo
  change d ≤ 4 at hi
  obtain ⟨a,ha,tag,cost⟩ := covers_choices (collapseAt j t mode) ((t-1)%4 == 0)
    ⟨d, by omega⟩ ⟨r, by omega⟩ m lo hr le (fun h hz => slot h (beq_iff_eq.mp hz))
  refine ⟨releaseAt t d a, direct_picked ht hd ha, ?_, ?_⟩
  · exact congrArg (fun g => (g, 4*((t-1)/4)+(t-1)%4+1, d))
      ((tags j t d mode a (r,m)).mpr tag)
  · change (prepaid a.1 a.2 : ℚ) ≤ (prepaid r m : ℚ)
    exact Nat.cast_le.mpr cost

private theorem direct_unique (j : ℕ) (mode : Option Bool) (x y : Offer)
    (hx : x ∈ directMenu j mode) (hy : y ∈ directMenu j mode)
    (eq : sameOffer j (modeTag j mode) x = sameOffer j (modeTag j mode) y) :
    charge x = charge y := by
  simp only [sameOffer, Prod.mk.injEq] at eq
  have dist := eq.2.2
  by_cases hz : x.2 = 0
  · have freeCost (a : Offer) (ha : a ∈ directMenu j mode) (h : a.2 = 0) :
        charge a = (1 : ℕ) := by
      rcases mem_insert.mp ha with rfl | ha
      · rfl
      rcases mem_insert.mp ha with rfl | ha
      · rfl
      obtain ⟨t,_,ha⟩ := mem_biUnion.mp ha
      obtain ⟨d,hd,ha⟩ := mem_biUnion.mp ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      change d = 0 at h
      have := (mem_Icc.mp hd).1
      omega
    exact (freeCost x hx hz).trans (freeCost y hy (dist.symm.trans hz)).symm
  have hyz : y.2 ≠ 0 := fun h => hz (dist.trans h)
  rcases mem_insert.mp hx with rfl | hx
  · exact (hz rfl).elim
  rcases mem_insert.mp hx with rfl | hx
  · exact (hz rfl).elim
  rcases mem_insert.mp hy with rfl | hy
  · exact (hyz rfl).elim
  rcases mem_insert.mp hy with rfl | hy
  · exact (hyz rfl).elim
  obtain ⟨t,ht,hx⟩ := mem_biUnion.mp hx
  obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨u,hu,hy⟩ := mem_biUnion.mp hy
  obtain ⟨e,he,hy⟩ := mem_biUnion.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have time := eq.2.1
  rw [release_time _ _ _ _ ht, release_time _ _ _ _ hu] at time
  change d = e at dist
  subst u
  subst e
  obtain ⟨lo,hi⟩ := mem_Icc.mp hd
  have pay := (valid_choices (collapseAt j t mode) ((t-1)%4 == 0)
    ⟨d, by omega⟩ lo a ha).2 b hb ((tags j t d mode a b).mp eq.1)
  exact congrArg (fun n : ℕ => (n : ℚ)) pay

private theorem direct_cheap (j : ℕ) (mode : Option Bool) :
    directMenu j mode ⊆ cheap j (modeTag j mode) := by
  intro x hx
  refine mem_filter.mpr ⟨direct_sub j mode hx, ?_⟩
  intro y hy same
  obtain ⟨z,hz,key,le⟩ := direct_cover j mode y hy
  exact (direct_unique j mode z x hz hx (key.trans same)).symm.le.trans le

def directPeak (k : Fin 3) (j s m : ℕ) (mode : Option Bool)
    (r : Group) (f : Rates → ℚ) :=
  let S : Finset ℚ := ((directMenu j mode).filter fun a => modeTag j mode a.1 = r).image
    (fun a => f (menuRate k j s m a) / charge a)
  (insert 0 S).max' (insert_nonempty ..)

theorem direct_peak (k : Fin 3) (j s m : ℕ) (mode : Option Bool)
    (r : Group) (f : Rates → ℚ) :
    directPeak k j s m mode r f = reducedPeak k j s m (modeTag j mode) r f := by
  let imageAt (S : Finset Offer) := (S.filter fun a => modeTag j mode a.1 = r).image
    (fun a => f (menuRate k j s m a) / charge a)
  have eq : imageAt (directMenu j mode) = imageAt (cheap j (modeTag j mode)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      obtain ⟨hd, tag⟩ := mem_filter.mp ha
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨direct_cheap j mode hd, tag⟩, rfl⟩
    · intro hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      obtain ⟨hc, tag⟩ := mem_filter.mp ha
      obtain ⟨hm, best⟩ := mem_filter.mp hc
      obtain ⟨b, hb, key, le⟩ := direct_cover j mode a hm
      have price := le_antisymm le (best b (direct_sub j mode hb) key)
      simp only [sameOffer, Prod.mk.injEq] at key
      refine mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, key.1.trans tag⟩, ?_⟩
      simp only [menuRate, key.2.1, key.2.2, price]
  exact congrArg (fun S : Finset ℚ => (insert 0 S).max' (insert_nonempty ..)) eq

def directCeiling (k : Fin 3) (j s m : ℕ) (mode : Option Bool) (r : Group) : Rates :=
  let h := directPeak k j s m mode r
  ⟨h Rates.selected, h Rates.joins, h Rates.away, h (fun a => a.away*a.fresh) / h Rates.away⟩

theorem direct_ceiling (k : Fin 3) (j s m : ℕ) (mode : Option Bool) (r : Group) :
    directCeiling k j s m mode r = ceilingRates k j s m (modeTag j mode) r := by
  rw [ceiling_eq]
  simp only [directCeiling, reducedCeiling, direct_peak]

def directAmount (k : Fin 3) (p : Fin 44) (s m : ℕ) (mode : Option Bool) (C : Multiset Group) :=
  line p m (C.map (directCeiling k p.val s m mode))

variable {A : Fin n → Finset (Core k)} {w : Path} {M : Fin n → ℚ}
   {g : Fin n → Paired.Status} {d : Fin n → ℤ} {inner : Fin n}

theorem direct_amount_le (p : Fin 44) (s m : ℕ) (mode : Option Bool)
    (packet : LivePacket k A w p.val M g d inner)
    (pre : Paired.Forest.Prefix (p.val+1) w (Event.path k x))
    (range : s=36 ∨ s=40 ∨ s=44) :
    line p m (picked s m (packet.population p.isLt pre)) ≤
      (∏ i, (credit (g i):ℚ)) * directAmount k p s m mode (groups (modeTag p.val mode) g) := by
  rw [directAmount, show directCeiling k p.val s m mode =
    ceilingRates k p.val s m (modeTag p.val mode) from funext (direct_ceiling k p.val s m mode)]
  exact amountLe p s m (modeTag p.val mode) packet pre range

#print axioms valid_choices
#print axioms covers_choices
#print axioms tags
#print axioms release_time
#print axioms direct_picked
#print axioms direct_sub
#print axioms direct_cover
#print axioms direct_unique
#print axioms direct_cheap
#print axioms direct_peak
#print axioms direct_ceiling
#print axioms direct_amount_le
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
