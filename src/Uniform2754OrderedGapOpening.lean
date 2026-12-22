import Uniform2754OrderedGapLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


namespace Opening

def team (n u cut : ℕ) (keep mask : ℕ → ℕ) (k : ℕ) : Team :=
  ⟨Paired.origin k,false,min (keep k) (cut+1-k),
    ⟨1,0,0,Replay.initial u n cut k⟩,⟨0,0,0,0⟩,mask k⟩

def ledger (n u cut : ℕ) (keep mask : ℕ → ℕ) : Ledger :=
  ⟨range (cut+1), team n u cut keep mask, seedReserve cut (Replay.initial u n cut)⟩

def policy (cut : ℕ) (keep : ℕ → ℕ) (next : Policy) : Policy :=
  fun j i w => if j = 0 then some (min (keep w.k) (cut+1-w.k)) else next j i w

variable {cut : ℕ} (keep mask : ℕ → ℕ)

theorem start (hu : 0 < u) :
    CoveredBy n (root n u) ((ledger n u cut keep mask).bill n) := by
  let f : ℕ → Position ℕ Bool := fun k => ⟨k,false,0⟩
  let X := seedSheet n cut (Replay.initial u n cut)
  have bounds (k) (h : k ∈ X.active) : k ≤ n ∧ k ≤ cut := by
    obtain ⟨a,b⟩ := mem_filter.mp h
    refine ⟨Nat.le_of_lt_succ (mem_range.mp a),?_⟩
    by_contra e
    exact b (if_neg e)
  apply begin_rows (range (cut+1)) (team n u cut keep mask) n u cut hu (f:=f)
  constructor
  · intro k hk
    have e := (bounds k hk).2
    simp [teamSheet,cells,f,selectBand,team,e]
  · intro x _ y _ e
    exact congrArg (fun j : Position ℕ Bool => j.1) e
  · intro k _
    rfl
  intro k hk
  obtain ⟨a,b⟩ := bounds k hk
  change (if k ≤ cut then Replay.initial u n cut k else 0) ≤ stateDigit (Replay.initial u n cut k) 0
  have small : Replay.initial u n cut k < 2^104 :=
    lt_of_le_of_lt (initial_size n u cut k hu a b) (by decide +kernel)
  rw [if_pos b,stateDigit,Replay.digit_limb]
  simp only [_root_.Uniform2754.Small.Packed.limb,pow_zero,Nat.div_one,Nat.mod_eq_of_lt small,le_refl]

theorem ready (next : Policy) (hu : Width u) (hn : n ≤ 73) (hc : cut ≤ n) (limit : cut ≤ 24) :
    (ledger n u cut keep mask).Ready n u 0 (policy cut keep next) := by
  constructor
  · constructor
    · simp [ledger,team,cells,card_sigma]
      omega
    intro k hk z hz
    change z < 1 at hz
    have hk' : k < cut+1 := mem_range.mp hk
    change k+0+0+(0+z) ≤ n
    omega
  · constructor
    · simp [ledger,team,cells,card_sigma]
    intro k _ z hz
    exact False.elim (Nat.not_lt_zero z hz)
  intro k hk
  have hk' : k < cut+1 := mem_range.mp hk
  have a : k + min (keep k) (cut+1-k) ≤ 25 := by omega
  have b : k + min (keep k) (cut+1-k) ≤ n+1 := by omega
  exact ⟨⟨hu,by decide,hn,(by decide : 1 ≤ 25),Nat.succ_le_succ (Nat.zero_le n),rfl,
    Nat.zero_le _,a,b,fun _ _ => rfl⟩,
    ⟨hu,by decide,hn,Nat.zero_le _,Nat.zero_le _,rfl,Nat.zero_le _,a,b,fun _ _ => rfl⟩⟩

#print axioms start
#print axioms ready
end Opening

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
