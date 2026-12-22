import Uniform2754OrderedStartEligible
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}



open Wide.Repair.Hybrid Coins.Account.CarrierTapePaid

variable {bs : List ℕ} {g : ℕ} {K T : Finset (Fin n)} {v : DrawRanks n}
    {S : Fin n → Finset Seed} {t : Tape} {q f : ℕ} {R : Ranks (Fin n)}
    {M : Policies} {u : Archive n} {flags : Fin n → Bool}

open HighSource.Rolling Coins.Account.Colors Coins.Account.CarrierClose
open Coins.Account.CarrierSupply Coins.Account.CarrierRolled Coins.Account.CarrierAccept

attribute [local irreducible] family eligible
namespace PhysicalRow

theorem paid (a : PhysicalRow k n j s) (hn : 0 < n) (hj : j < 26) (h : Fin n → Bool)
    (wave : WaveCap n q f) (g : ℕ) (M : Policies)
    (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (budget : ∀ d ∈ datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    wholeMean' (allowed (eligible a.P) a.pools) (fun z => Contacts.Masks.ind
      (allEvent univ s (j+1) q f (datesFrom s) h z)) ≤
      a.fee h (fun d => (binTable n (W d)).step d) := by
  obtain ⟨h4,hs,lo⟩ := a.cut
  obtain ⟨frame,p,e⟩ := a.complete
  rw [maskMean hn]
  exact initialBound a.w e hj lo (by omega) a.exposed a.past
    (goalRepr (by omega) (by omega) a.site) (S:=a.pools)
    (fun _ _ m => memFamily.mp m) h h4 hs
    (fun i => by
      have bound := _root_.Uniform2754.OrderedStart.Pivot.bounded e i
      have seen := _root_.Uniform2754.OrderedStart.Pivot.seenExposure e hj k a.w i
      exact familyStable (by omega : s ≤ 44) (((a.past i).later (by omega)).both
        (seen.later (by omega))))
    (invEligible a.exposed (by omega)) wave g M W budget

def totalFee (a : PhysicalRow k n j s) (L : ℕ → Rolling.Step) := ∑ h, a.fee h L

def covers (a : PhysicalRow k n j s) (b : Bucket n) (x : Ticket) :=
  a.P x ∧ (∀ i, a.ownersAt i (b i)) ∧
    ∀ u, (CarrierEncode.owners (b,x), CarrierEncode.front s (drawOf (b,x)) u) ∈ a.codes

def standsFor (k : Fin 3) (P : Ticket → Prop) (x : Ticket) :=
  ∃ z, P z ∧ turnTape z = turnTape x ∧ Event.path k z = Event.path k x

def coded (a : PhysicalRow k n j s) (b : Bucket n) (x : Ticket) :=
  standsFor k a.P x ∧ (∀ i, standsFor k (a.ownersAt i) (b i)) ∧
    ∀ u, (CarrierEncode.owners (b,x), CarrierEncode.front s (drawOf (b,x)) u) ∈ a.codes

theorem substitute (hj : j < 26) (hc : validCut j s) (i : Fin n)
    (cf : firstContact k (j+1) x (b i) (vs i)) (hp : standsFor k P (b i)) :
    seedsOf (j+1) b vs i ∈ family k (j+1) s ((Event.path k x).site (j+1)) P := by
  obtain ⟨z,p,tape,path⟩ := hp
  obtain ⟨_,hs,lo⟩ := hc
  obtain ⟨v,hv,lag⟩ := fc_cover (k:=k) (B:=j+1) (r:=x) (y:=b i) (by omega)
  have h := cf.2.1 v hv
  have lane := lane_copies (t:=s) cf.1
    (exposes_turn cf.1.2.2 cf.1.1.2.1) (by omega) (by omega)
  refine memFamily.mpr ⟨z,p,tape,?_⟩
  rw [path]
  exact lane.1

theorem codedPrice {J : Type} [Fintype J] (hn : 0 < n) (hj : j < 26) (hc : validCut j s) (m : Fin 9)
    (rows : J → PhysicalRow k n j s)
    (cover : ∀ b x, completeClass j (span j) (span_le j) m k n b x →
      ∃ i, (rows i).coded b x)
    (wave : WaveCap n q f) (g : ℕ) (M : Policies)
    (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (budget : ∀ d ∈ datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    piece k n j m ≤ Load.unitCap k *
      ((∑ i, (rows i).totalFee (fun d => (binTable n (W d)).step d) *
        Fintype.card Tape * (rows i).codes.card) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
  obtain ⟨h4,hs,lo⟩ := hc
  refine (frontPrice (k:=k) (B:=j+1) (j:=j) h4 hs (by omega) (by omega) (by omega)
    (completeClass j (span j) (span_le j) m)
    (fun i : J × (Fin n → Bool) => allowed (eligible (rows i.1).P) (rows i.1).pools)
    Prod.snd (fun i => (rows i.1).codes) (fun i => (rows i.1).fee i.2
      (fun d => (binTable n (W d)).step d)) ?_ ?_
    (fun i => (rows i.1).paid hn hj i.2 wave g M W budget)).trans_eq ?_
  · intro b x p
    exact ⟨fun t _ l => p.1.1.1.1 t l,p.1.1.1.2⟩
  · intro b x p vs cf
    obtain ⟨i,px,own,code⟩ := cover b x p
    obtain ⟨z,hz,tape,path⟩ := px
    have ht : turnTape x ∈ eligible (rows i).P :=
      memEligible.mpr ⟨z,hz,tape⟩
    refine ⟨(i,fun l => Account.live (play (seedsOf (j+1) b vs l)) (goal (j+1) (turnTape x))
      s),code,rfl,fun l => ?_⟩
    dsimp only
    rw [allowed,if_pos ht,pools,←(rows i).site z hz,path]
    exact substitute hj ⟨h4,hs,lo⟩ l (cf l) (own l)
  rw [Fintype.sum_prod_type]
  simp only [←sum_mul,totalFee]

theorem price {J : Type} [Fintype J] (hn : 0 < n) (hj : j < 26) (hc : validCut j s) (m : Fin 9)
    (rows : J → PhysicalRow k n j s)
    (cover : ∀ b x, completeClass j (span j) (span_le j) m k n b x →
      ∃ i, (rows i).covers b x)
    (wave : WaveCap n q f) (g : ℕ) (M : Policies)
    (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (budget : ∀ d ∈ datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    piece k n j m ≤ Load.unitCap k *
      ((∑ i, (rows i).totalFee (fun d => (binTable n (W d)).step d) *
        Fintype.card Tape * (rows i).codes.card) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
  refine codedPrice hn hj hc m rows ?_ wave g M W budget
  intro b x h
  obtain ⟨i,p,r,l⟩ := cover b x h
  exact ⟨i,⟨x,p,rfl,rfl⟩,fun j => ⟨b j,r j,rfl,rfl⟩,l⟩

#print axioms price
end PhysicalRow
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
