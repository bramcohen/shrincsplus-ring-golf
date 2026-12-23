import Uniform2754ChainThreeLocal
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
open Coins.Account

def options (lit : Bool) : Finset Lane :=
  if lit then {.centered} else {.a,.b,.c,.d,.none}

def update (l : Lane) (z : Census) : Census :=
  ⟨takeBit (l=.centered)+z.centers,takeBit (l=.a)+z.a,takeBit (l=.b)+z.b,
    takeBit (l=.c)+z.c,takeBit (l=.d)+z.d⟩

theorem consCount (l : Lane) (a : Lanes n) :
    Coins.Account.census (Fin.cons l a : Lanes (n+1)) = update l (Coins.Account.census a) := by
  simp only [Coins.Account.census,update,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

def step (lit : Bool) (r : Lane → ℚ) (f : Census → ℚ) (z : Census) :=
  ∑ l ∈ options lit, r l * f (update l z)

def fold : (n : ℕ) → (Fin n → Bool) → (Fin n → Lane → ℚ) → (Census → ℚ) → ℚ
  | 0,_,_,f => f ⟨0,0,0,0,0⟩
  | n+1,H,r,f => fold n (fun i => H i.succ) (fun i => r i.succ) (step (H 0) (r 0) f)

theorem startIff (H : Fin n → Bool) (a : Lanes n) :
    a ∈ startSet H ↔ ∀ i, a i = .centered ↔ H i = true :=
  ⟨fun m => (mem_filter.mp m).2,startMem H a⟩

theorem optionsIff (h : Bool) (l : Lane) :
    l ∈ options h ↔ (l = .centered ↔ h = true) := by
  cases h <;> cases l <;> simp [options]

theorem startEq (H : Fin (n+1) → Bool) :
    startSet H = (options (H 0) ×ˢ startSet (fun i : Fin n => H i.succ)).map
      (Fin.consEquiv (fun _ : Fin (n+1) => Lane)).toEmbedding := by
  ext a
  rw [startIff,mem_map]
  constructor
  · intro h
    refine ⟨(a 0,fun i => a i.succ),mem_product.mpr
      ⟨(optionsIff ..).mpr (h 0),(startIff ..).mpr fun i => h i.succ⟩,?_⟩
    exact (Fin.consEquiv (fun _ : Fin (n+1) => Lane)).apply_symm_apply a
  rintro ⟨⟨l,b⟩,m,rfl⟩
  obtain ⟨hl,hb⟩ := mem_product.mp m
  intro i
  change (Fin.cons l b : Lanes (n+1)) i = .centered ↔ _
  cases i using Fin.cases with
  | zero => exact (optionsIff ..).mp hl
  | succ j => simpa only [Fin.cons_succ] using (startIff ..).mp hb j

theorem foldEq (H : Fin n → Bool) (r : Fin n → Lane → ℚ) (f : Census → ℚ) :
    fold n H r f = ∑ a ∈ startSet H, (∏ i,r i (a i)) * f (Coins.Account.census a) := by
  induction n generalizing f with
  | zero =>
    have eq : startSet H = {fun _ => .none} := by
      ext a
      rw [startIff,mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _,fun _ i => Fin.elim0 i⟩
    simp [fold,eq,Coins.Account.census]
  | succ n ih =>
    rw [fold,ih,startEq,sum_map,sum_product,sum_comm]
    apply sum_congr rfl
    intro a _
    rw [step,mul_sum]
    apply sum_congr rfl
    intro l _
    have c : Coins.Account.census ((Fin.consEquiv (fun _ : Fin (n+1) => Lane)) (l,a)) =
        update l (Coins.Account.census a) := consCount l a
    simp only [Equiv.toEmbedding_apply,Fin.consEquiv_apply,c,Fin.prod_univ_succ,
      Fin.cons_zero,Fin.cons_succ]
    ring

#print axioms foldEq

open Colors

def rowValue (P : Pool n) (d : ℕ) (L : ℕ → Rolling.Step) (t : Directions) :=
  fold n P.hot
    (fun i l => Idle.debit (P.seeds t i).card (P.initial t i) d l (P.density t i))
    (fun z => (Colors.scale z : ℚ) * rolled L d z)

theorem idleEq (P : Pool n) (d : ℕ) (L : ℕ → Rolling.Step) :
    idleRate P.density P.seeds P.initial P.hot d L = avg (rowValue P d L) := by
  unfold idleRate
  apply congrArg
  funext t
  rw [rowValue,foldEq]
  rfl

#print axioms idleEq

theorem poolPrice (P : Pool n) (k : Fin 3) (d : ℕ) (W : Price) :
    P.idlePrice k d W = Load.unitCap k *
      (avg (rowValue P d (fun b => (binTable n (W b)).step b)) *
        Fintype.card Directions * P.codes.card / Fintype.card Ticket) /
        Fintype.card (Bucket n) := by
  rw [Pool.idlePrice,idleEq]

#print axioms poolPrice

end Opening
end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
