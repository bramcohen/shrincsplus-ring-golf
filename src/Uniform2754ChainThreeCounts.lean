import Uniform2754ChainThreeTight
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


namespace Project


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired


open Coins CarrierEvent CarrierEncode.OwnerCode



variable {d a : ℕ}


open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix





namespace Counts
open Coins.Density
local notation "edge" => _root_.Short2755.Primary.RootGame.Alias29.step

def turn (b : Bool) : Site ≃ Site :=
  Equiv.ofBijective (fun x => edge x b) (Finite.injective_iff_bijective.mp (moveInjective b))

def previous (y : Site) (b : Bool) : Site :=
  ⟨(if y.val%2 = b.toNat then y.val else y.val + 2049)/2, by split <;> omega⟩

theorem turnBack (b : Bool) (y : Site) : (turn b).symm y = previous y b := by
  apply (turn b).injective
  rw [Equiv.apply_symm_apply]
  change y = edge (previous y b) b
  apply Fin.ext
  cases b <;> simp only [previous,_root_.Short2755.Primary.RootGame.Alias29.step,Bool.toNat_false,Bool.toNat_true] <;> split <;> omega

#print axioms turnBack

def prior {d : ℕ} (z : Key (d+1)) (b : Bool) : Key d :=
  ((turn b).symm z.1,fun i => if h : i.val < 46-(d+1) then z.2 ⟨i.val,h⟩ else b)

theorem priorKey (hd : d < 46) (x : Seed) (z : Key (d+1)) (b : Bool) :
    Density.key d x = prior z b ↔
      Density.key (d+1) x = z ∧ (play x).dir d = b := by
  constructor
  · intro h
    have bit := congrFun (congrArg Prod.snd h) ⟨45-d,by omega⟩
    change (play x).dir d = _ at bit
    simp only [prior,dif_neg (by omega : ¬45-d < 46-(d+1))] at bit
    refine ⟨Prod.ext ?_ (funext fun i => ?_),bit⟩
    · change (play x).site (d+1) = _
      rw [Path.follows,bit]
      exact (Equiv.eq_symm_apply (turn b)).mp (congrArg Prod.fst h)
    have e := congrFun (congrArg Prod.snd h) ⟨i.val,by omega⟩
    simp only [prior,dif_pos i.isLt] at e
    exact e
  rintro ⟨h,rfl⟩
  refine Prod.ext ?_ (funext fun i => ?_)
  · exact (Equiv.eq_symm_apply (turn _)).mpr (congrArg Prod.fst h)
  change x.2 ⟨i.val,_⟩ = if hi : i.val < 46-(d+1) then z.2 ⟨i.val,hi⟩ else (play x).dir d
  split
  next hi => exact congrFun (congrArg Prod.snd h) ⟨i.val,hi⟩
  exact congrArg x.2 (Fin.ext (by dsimp;omega))

#print axioms priorKey

abbrev Gate := ℕ → Site → Bool → Prop

def allowed (I : Site → Prop) (G : Gate) : ℕ → Finset Seed
  | 0 => univ.filter fun x => I x.1
  | d+1 => (allowed I G d).filter fun x => G d ((play x).site d) ((play x).dir d)

def table (I : Site → Prop) (G : Gate) : ℕ → Site → ℕ
  | 0,y => if I y then 1 else 0
  | d+1,y => ∑ b : Bool, if G d ((turn b).symm y) b then table I G d ((turn b).symm y) else 0


variable (I : Site → Prop) (G : Gate)

theorem splitGate (hd : d < 46) (z : Key (d+1)) (b : Bool) :
    (Density.fiber (allowed I G (d+1)) z).filter (fun x => (play x).dir d = b) =
      if G d ((turn b).symm z.1) b then Density.fiber (allowed I G d) (prior z b) else ∅ := by
  ext x
  simp only [Density.fiber,allowed,mem_filter,priorKey hd]
  have same (h : Density.key (d+1) x = z) (e : (play x).dir d = b) :
      (play x).site d = (turn b).symm z.1 :=
    congrArg Prod.fst ((priorKey hd x z b).mpr ⟨h,e⟩)
  split
  next q =>
    rw [mem_filter]
    constructor
    · rintro ⟨⟨⟨m,_⟩,h⟩,e⟩
      exact ⟨m,h,e⟩
    rintro ⟨m,h,e⟩
    exact ⟨⟨⟨m,by rw [same h e,e];exact q⟩,h⟩,e⟩
  next q =>
    simp only [notMem_empty,iff_false]
    rintro ⟨⟨⟨_,m⟩,h⟩,e⟩
    exact q (by rwa [same h e,e] at m)

theorem multiplicity (hd : d ≤ 46) (z : Key d) :
    (Density.fiber (allowed I G d) z).card = table I G d z.1 := by
  induction d with
  | zero =>
    have e : Density.fiber (allowed I G 0) z = if I z.1 then Density.fiber univ z else ∅ := by
      ext x
      have q (h : Density.key 0 x = z) : x.1 = z.1 := congrArg Prod.fst h
      split <;> simp only [allowed,Density.fiber,mem_filter,mem_univ,true_and,notMem_empty] <;> grind
    rw [e,table]
    split <;> simp [fullFiber (by decide : 0 ≤ 46)]
  | succ d ih =>
    rw [card_eq_sum_card_fiberwise (f:=fun x : Seed => (play x).dir d)
      (t:=univ) (fun _ _ => mem_univ _),table]
    apply sum_congr rfl
    intro b _
    rw [splitGate I G (by omega)]
    split
    · exact ih (by omega) _
    exact card_empty

#print axioms multiplicity


theorem peakEq (hd : d ≤ 46) :
    peak d (allowed I G d) = univ.sup (table I G d) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro z _
    rw [multiplicity I G hd]
    exact le_sup (f:=table I G d) (mem_univ _)
  apply Finset.sup_le
  intro y _
  let z : Key d := (y,fun _ => false)
  have e := le_sup (f:=fun q => (Density.fiber (allowed I G d) q).card) (mem_univ z)
  rw [multiplicity I G hd] at e
  exact e

theorem cardinal (hd : d ≤ 46) :
    (allowed I G d).card = (∑ y, table I G d y) * 2^(46-d) := by
  rw [card_eq_sum_card_fiberwise (f:=Density.key d) (t:=univ) (fun _ _ => mem_univ _)]
  change (∑ z : Key d, (Density.fiber (allowed I G d) z).card) = _
  simp only [multiplicity I G hd,Fintype.sum_prod_type,Finset.sum_const,card_univ,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,smul_eq_mul]
  rw [←mul_sum,mul_comm]

#print axioms peakEq
#print axioms cardinal

end Counts
end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
