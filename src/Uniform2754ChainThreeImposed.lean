import Uniform2754ChainThreePins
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


def force (k : Fin 3) (u : Fin 64) (j : Fin 44) (t : Directions) (i : ℕ) :=
  if i ≤ j.val then bitAt t i else (frameAt k u j.val t).turnBit false

theorem forceSwap (k : Fin 3) (u : Fin 64) (j : Fin 44) (t : Directions) (b : Coins.Pair) :
    force k u j (swapEnds t b) = force k u j t := by
  funext i
  unfold force
  rw [frameSwap k u j.isLt]
  split
  · exact swapBit _ _ (by omega)
  rfl

def walk (f : ℕ → Bool) : ℕ → Site
  | 0 => siteAt 0
  | i+1 => _root_.Short2755.Primary.RootGame.Alias29.step (walk f i) (f i)

def fixed (f : ℕ → Bool) (d : ℕ) :=
  univ.filter fun x : Seed => x.1 = siteAt 0 ∧ ∀ i < d, bitAt x.2 i = f i

theorem fixedMem {f : ℕ → Bool} {x : Seed} :
    x ∈ fixed f d ↔ x.1 = siteAt 0 ∧ ∀ i < d, bitAt x.2 i = f i := by
  simp only [fixed,mem_filter,mem_univ,true_and]

attribute [local irreducible] fixed

theorem fixedStable {f : ℕ → Bool} (hd : d ≤ 44) : Coins.stable (fixed f d) := by
  intro x hx b
  rw [fixedMem] at hx ⊢
  exact ⟨hx.1,fun i hi => (swapBit x.2 b (by omega : i < 44)).trans (hx.2 i hi)⟩

theorem fixedEnd {f : ℕ → Bool} {x : Seed} (h : x ∈ fixed f d) :
    (play x).site d = walk f d := by
  rw [fixedMem] at h
  induction d with
  | zero => exact h.1
  | succ d ih =>
    rw [Path.follows,walk,ih ⟨h.1,fun i hi => h.2 i (by omega)⟩]
    exact congrArg _ (h.2 d (by omega))

theorem fixedDensity (f : ℕ → Bool) (d : ℕ) :
    Density.bounded d (fixed f d) (1 / 2^d) := by
  intro z
  rw [div_mul_cancel₀ _ (by positivity)]
  apply Nat.cast_le_one.mpr
  apply card_le_one.mpr
  intro x hx y hy
  simp only [Density.fiber,mem_filter,fixedMem] at hx hy
  refine Prod.ext (hx.1.1.trans hy.1.1.symm) (funext fun i => ?_)
  by_cases a : i.val < 46-d
  · exact congrFun (congrArg Prod.snd (hx.2.trans hy.2.symm)) ⟨i.val,a⟩
  have h := (hx.1.2 (45-i.val) (by omega)).trans (hy.1.2 _ (by omega)).symm
  simpa only [bitAt,show 45-(45-i.val)=i.val by omega] using h

def imposed (k : Fin 3) (u : Fin 64) (j : Fin 44) (hd : d ≤ 44) : Journey d where
  atEnd := ⟨fun t => walk (force k u j t) d,fun t b => by rw [forceSwap]⟩
  support t := fixed (force k u j t) d
  mass := 1 / 2^d * 2^46
  stable _ := fixedStable hd
  invariant t b := by rw [forceSwap]
  sparse t := sparseOfBound hd (by positivity) (fixedDensity (force k u j t) d)
    (fun _ hx _ hy => (fixedEnd hx).trans (fixedEnd hy).symm)
  land _ _ h := fixedEnd h

#print axioms imposed

theorem Holds.imposed {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {r : Ticket}
    {b : Bucket (n+1)} {p : Atom n} (h : Holds j s hj g k r b p) :
    physicalSeeds k b r 0 ∈
      (Project.imposed k r.1.1 j (cut j s hj).isLt.le).support (turnTape r) := by
  let c := cut j s hj
  have e : getHead c (draw k (b 0)) = prescribed j s hj k r := h.1
  have m : Event.owner k (b 0) = Event.owner k r := congrArg Prod.fst e
  have q : root k (b 0).1.1 = root k r.1.1 := by
    have a := congrArg Fin.val m
    exact Fin.ext a
  apply fixedMem.mpr
  constructor
  · change OwnerCode.offset k r.1.1 (b 0).1.1 = _
    rw [OwnerCode.offset,q,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.normal]
    simp [Geometry.size]
  intro i hi
  have bit : Event.turn (b 0) i =
      (if i ≤ j.val then Event.turn r i else (firstFrame k r j.val).turnBit false) :=
    congrFun (congrArg Prod.snd e) ⟨i,hi⟩
  change bitAt (turnTape (b 0)) i = force k r.1.1 j (turnTape r) i
  rw [actualTurn _ (by omega),force,actualTurn _ (by omega),actualFrame k r (by omega)]
  exact bit

theorem imposedCost (j : Fin 44) (k : Fin 3) (u : Fin 64) (hd : d ≤ 44) :
    (imposed k u j hd).mass * 2^d = 2^46 := by
  change (1 / (2:ℚ)^d * 2^46) * 2^d = _
  rw [mul_right_comm,div_mul_cancel₀ _ (by positivity),one_mul]

#print axioms Holds.imposed
#print axioms imposedCost

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
