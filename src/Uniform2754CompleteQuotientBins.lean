import Uniform2754CompleteFrontBins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]


open Rolling Colors CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept
open Suffix (Role)

namespace OwnerCode

abbrev Owner := Fin 64

def root (k : Fin 3) (u : Owner) : Site :=
  ⟨u.val % Event.width k,lt_of_lt_of_le (Nat.mod_lt _ (Event.limits k).1)
    ((Event.limits k).2.trans (by decide))⟩

def offset (k : Fin 3) (u v : Owner) := AnyCut.normal (root k u) 0 0 (root k v)

theorem trackOwner (k : Fin 3) (r x : Ticket) (d : ℕ) (hi : d ≤ 46) :
    (Coins.through (turnTape x) (offset k r.1.1 x.1.1)).site d =
      AnyCut.normal ((Event.path k r).site 0) 0 d ((Event.path k x).site d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Path.follows,Path.follows (Event.path k x),normalStep _ (by omega),ih (by omega)]
    have bit : Coins.bitAt (turnTape x) d = Event.turn x d := by
      simp only [Coins.bitAt,turnTape,show 45-(45-d)=d by omega]
    exact congrArg _ bit

/-- The physical turn tape determines the whole lane. Rewinding from
its first contact recovers the difference of the original owner sites. -/
theorem startEq {v : Role} {r x : Ticket} (cf : firstContact k 0 r x v) :
    Coins.start 0 (turnTape x) v = offset k r.1.1 x.1.1 := by
  have hi := fc_land cf (by decide)
  have h := Coins.siteSame (tracks_of_contact cf.1)
    (exposes_turn cf.1.2.2 cf.1.1.2.1) le_rfl
    (show 0+v.lag ≤ 46 by omega)
  exact (Coins.travel _ (0+v.lag)).injective
    (h.trans (trackOwner k r x _ (by omega)).symm)

#print axioms startEq

/-- The root owner is retained. A helper needs only its quotient,
since its starting offset gives the residue modulo the lane width. -/
def quotients (k : Fin 3) (z : Bucket n × Ticket) : Fin (n+1) → Owner :=
  Fin.cons z.2.1.1 fun i => ⟨(z.1 i).1.1.val / Event.width k,
    lt_of_le_of_lt (Nat.div_le_self ..) (z.1 i).1.1.isLt⟩

theorem recoverOwners {z y : Bucket n × Ticket}
    (h : quotients k z = quotients k y)
    (a : ∀ i, offset k z.2.1.1 (z.1 i).1.1 = offset k y.2.1.1 (y.1 i).1.1) :
    owners z = owners y := by
  have u : z.2.1.1 = y.2.1.1 := by simpa [quotients] using congrFun h 0
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simpa [CarrierEncode.owners] using u
  have d : (z.1 l).1.1.val / Event.width k = (y.1 l).1.1.val / Event.width k := by
    simpa [quotients] using congrArg Fin.val (congrFun h l.succ)
  have o : offset k z.2.1.1 (z.1 l).1.1 = offset k y.2.1.1 (y.1 l).1.1 :=
    a l
  rw [u,offset,offset,normalEq] at o
  have m : (z.1 l).1.1.val % Event.width k = (y.1 l).1.1.val % Event.width k :=
    congrArg Fin.val o
  simp only [CarrierEncode.owners,Fin.cons_succ]
  apply Fin.ext
  exact (Nat.mod_add_div _ (Event.width k)).symm.trans
    ((congrArg₂ (· + ·) m (congrArg (Event.width k * ·) d)).trans (Nat.mod_add_div ..))

def compact (k : Fin 3) (d : ℕ) (V : Bucket n × Ticket → Fin n → Role)
    (p : (Bucket n × Ticket) × DrawRanks n) : Round n × PrefixCode n :=
  ((front d p.2 (drawOf p.1),turnTape p.1.2,seedsOf 0 p.1.1 (V p.1)),
    quotients k p.1,front d (drawOf p.1) p.2)

theorem compactInj (d : ℕ) (V : Bucket n × Ticket → Fin n → Role)
    (cf : ∀ z i, firstContact k 0 z.2 (z.1 i) (V z i)) :
    Function.Injective (compact k d V) := by
  rintro ⟨z,u⟩ ⟨y,v⟩ e
  simp only [compact,Prod.mk.injEq] at e
  apply repackInj 0 d V
  simp only [repack,Prod.mk.injEq]
  refine ⟨e.1,recoverOwners e.2.1 ?_,e.2.2⟩
  intro i
  rw [← startEq (cf z i),← startEq (cf y i)]
  exact congrArg Prod.fst (congrFun e.1.2.2 i)

#print axioms compactInj

end OwnerCode

open OwnerCode (compact compactInj quotients)

/-- The recovery code can remember correlations between earlier ranks
and the target owner and helper quotients. Every completion of its unused late ranks is allowed. -/
def quotientFits (k : Fin 3) (s : ℕ) (S : Tape → Fin n → Finset Seed) (H : Fin n → Bool)
    (O : Finset (PrefixCode n)) (z : Bucket n × Ticket) (vs : Fin n → Role) :=
  (∀ u, (quotients k z,front s (drawOf z) u) ∈ O) ∧
    H = (fun i => live (play (seedsOf 0 z.1 vs i)) (goal 0 (turnTape z.2)) s) ∧
    ∀ i, seedsOf 0 z.1 vs i ∈ S (turnTape z.2) i

/-- Count the legal prefix codes in each row. Trading the other ranks
with a free draw leaves the rolling price independent of the code. -/
theorem quotientCount (h4 : s%4=0) (hs : s ≤ 36) (hj : j < s)
    (A : Finset (Bucket n × Ticket)) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (PrefixCode n)) (rate : J → ℚ)
    (suf : ∀ z ∈ A, HighSource.suffix k n z.2 j z.1)
    (cover : ∀ z ∈ A, ∀ vs, (∀ i, firstContact k 0 z.2 (z.1 i) (vs i)) →
      ∃ a, quotientFits k s (S a) (H a) (O a) z vs)
    (paid : ∀ a, wholeMean' (S a) (fun r => Masks.ind
      (allEvent univ s 0 q f (datesFrom s) (H a) r)) ≤ rate a) :
    (A.card : ℚ) * Fintype.card (DrawRanks n) ≤ ∑ a, rate a * Fintype.card (DrawRanks n) * Fintype.card Tape * (O a).card := by
  let V := fun z : Bucket n × Ticket =>
    (fc_roles (k:=k) (B:=0) (xt:=z.2) (b:=z.1) (by omega)).choose
  have cf (z : Bucket n × Ticket) : ∀ i, firstContact k 0 z.2 (z.1 i) (V z i) :=
    (fc_roles (k:=k) (B:=0) (xt:=z.2) (b:=z.1) (by omega)).choose_spec
  let E := fun a => possible' (S a) (allEvent univ s 0 q f (datesFrom s) (H a)) ×ˢ O a
  let dec : DecidableEq (Round n × PrefixCode n) := Classical.typeDecidableEq _
  have cnt : (A ×ˢ (univ : Finset (DrawRanks n))).card ≤ (univ.biUnion E).card := by
    apply card_le_card_of_injOn (compact k s V)
    · rintro ⟨z,u⟩ hz
      have hz' : z ∈ A := (mem_product.mp hz).1
      obtain ⟨a,o,h,p⟩ := cover z hz' (V z) (cf z)
      refine mem_biUnion.mpr ⟨a,mem_univ _,?_⟩
      let R : Round n := (front s u (drawOf z),turnTape z.2,seedsOf 0 z.1 (V z))
      change (R,quotients k z,front s (drawOf z) u) ∈
        possible' (S a) (allEvent univ s 0 q f (datesFrom s) (H a)) ×ˢ O a
      rw [mem_product]
      refine ⟨?_,o u⟩
      have event : allEvent univ s 0 q f (datesFrom s) (H a) R := by
        rw [h]
        exact frontEvent h4 hs (Nat.zero_le _) (by decide) (cf z) hj (suf z hz') u
      simp only [possible',mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
      exact ⟨p,event⟩
    exact (compactInj s V cf).injOn
  rw [card_product,card_univ] at cnt
  rw [← Nat.cast_mul]
  refine (Nat.cast_le.mpr (cnt.trans card_biUnion_le)).trans ?_
  simp only [E,Nat.cast_sum,card_product,Nat.cast_mul,countPossible']
  apply sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (paid a) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)


/-- Convert a suffix price back into the physical units for an arbitrary
occurrence, without an extra lane multiplicity. -/
theorem quotientPrice (h4 : s%4=0) (hs : s ≤ 36) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (PrefixCode n)) (rate : J → ℚ)
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k 0 x (b i) (vs i)) →
      ∃ a, quotientFits k s (S a) (H a) (O a) (b,x) vs)
    (paid : ∀ a, wholeMean' (S a) (fun r => Masks.ind
      (allEvent univ s 0 q f (datesFrom s) (H a) r)) ≤ rate a) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ((∑ a, rate a * Fintype.card Tape * (O a).card) / Fintype.card Ticket) /
        Fintype.card (Bucket n) := by
  let A := (univ : Finset (Bucket n × Ticket)).filter fun z => P k n z.1 z.2
  have cnt := quotientCount (k:=k) h4 hs hj A S H O rate
    (fun z hz => suf _ _ (mem_filter.mp hz).2)
    (fun z hz => cover _ _ (mem_filter.mp hz).2) paid
  have count : occurrenceCost P k n = Load.unitCap k *
      ((A.card : ℚ) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
    unfold occurrenceCost A
    simp only [avg,←mul_sum,←sum_div,Masks.ind]
    rw [←sum_boole,Fintype.sum_prod_type]
  have bound : (A.card : ℚ) ≤ ∑ a, rate a * Fintype.card Tape * (O a).card := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < Fintype.card (DrawRanks n) by positivity)
    rw [sum_mul]
    refine cnt.trans_eq (sum_congr rfl ?_)
    intro a _
    ring
  rw [count]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right bound (Nat.cast_nonneg _)) (Load.capPos k)) (Nat.cast_nonneg _)

#print axioms quotientCount
#print axioms quotientPrice
theorem quotientBins (h4 : s%4=0) (hs : s ≤ 36) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (PrefixCode n))
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k 0 x (b i) (vs i)) →
      ∃ a, quotientFits k s (S a) (H a) (O a) (b,x) vs)
    (C : J → Tape → Fin n → Account) (acc : Accounts' n s 0 S H C)
    (d : J → Tape → Fin n → ℚ) (lim : ∀ i t, Limits s (S i t) (C i t) (d i t))
    (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ((∑ i, densityRate (d i) (S i) (C i) (H i) s (fun b => (binTable n (W b)).step b) *
        Fintype.card Tape * (O i).card) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
  let L := fun b => (binTable n (W b)).step b
  refine quotientPrice (q:=q) (f:=f) h4 hs hj P S H O
    (fun i => densityRate (d i) (S i) (C i) (H i) s L) suf cover ?_
  intro i
  have accept : ∀ b∈datesFrom s,Colors.accepts (n:=n) g q f b M (L b) :=
    accept_of_menu (canonicalMenu fun b => binTable n (W b)) (fun b => binTable n (W b))
      (fun _ _ => List.mem_singleton_self _)
      (fun b _ => canonicalCovers (fun b => binTable n (W b)) b)
      (fun b m => suppliesOf (bound b m))
  exact densityRolling (E:=endTariff) (T:=rolled L) (L:=L) (by omega : 0 ≤ 44)
    (calendarFrom h4 hs) wave.hq wave.vr univ
    (fun _ => _root_.le_max_left _ _) (fun _ => _root_.le_max_right _ _)
    (acc.ok i) (acc.inv i) (H i) (C i) (acc.initial i) (acc.hot i) (lim i) g M
    (rolledGood L) (tariffEnd (rolledGood L) (fun k h _ => rolledPay L k h))
    accept (rolledSteps L h4 hs) (startSet (H i)) (startMem (H i))

#print axioms quotientBins
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
