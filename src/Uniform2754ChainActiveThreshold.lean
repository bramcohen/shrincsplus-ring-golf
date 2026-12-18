import Uniform2754ChainActiveBill
import Uniform2754ChainMask
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

def channel (r : Run) : ChainMask.Route where
  test := univ.filter fun i => Paths.select (r.atom 2) i
  auto := univ.filter fun i => (r.atom 2).visit = i.val

theorem sameOffer (b : ℕ) (r : Run) (z : Fin (Paths.radix b)) :
    ChainMask.signal (Paths.cap b) (Paths.vec b) (channel r) z =
      Paths.offerAt b (r.atom 2) z := by
  funext i
  simp [ChainMask.signal,channel,Paths.offerAt]

variable {J : Type} [Fintype J] [DecidableEq J]

theorem sameRank (b : ℕ) (r : J → Run) (z : J → Fin (Paths.radix b)) :
    ChainMask.covered (Paths.cap b) (Paths.vec b) (fun j => channel (r j)) z =
      Frame.outcome b r z := by
  unfold ChainMask.covered ChainMask.count Frame.outcome Contacts.admitted
  simp only [sameOffer,_root_.Alias29.Transform.maximum,_root_.Alias29.Transform.Dep.maximum,
    mem_univ,forall_const,Paths.vec]
  congr 1

abbrev Options (u b : ℕ) (c : Kind) :=
  {k : Fin (choices u b c).length // ((choices u b c).get k).shape ≠ .dark}
def move {u b : ℕ} {c : Kind} (k : Options u b c) := (choices u b c).get k.val

-- A label has a fixed output kind, or contributes zero to that coefficient.
def charge (sw sh : Bool) (d : Fin 4) (S : Finset ℕ) (c y : Kind) (r : Paired.Choice) : ℚ :=
  if output r=y then (∏ e ∈ S, skip e r.run) * unitCost sw sh d c r else 0

def transformed (u b : ℕ) (s : J → Kind) (sw sh : Bool) (d : Fin 4)
    (S : Finset ℕ) (y : J → Kind) (j : ℕ) :=
  ∑ t ∈ _root_.Alias29.Transform.box (ChainMask.top (Paths.cap b)),
    (ChainMask.weight (Paths.cap b) (Paths.vec b) (fun f => bin (Paths.radix b) f j) t:ℚ) *
      ∏ x, ∑ k : Options u b (s x),
        (ChainMask.column (Paths.cap b) (Paths.vec b) (channel (move k).run) t:ℚ) *
          charge sw sh d S (s x) (y x) (move k)

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

def out (k : Pick u b s P) (x : ↥P) := output (emit k x)
def raw (k : Pick u b s P) (sw sh : Bool) (d : Fin 4) (j : ℕ) : ℕ :=
  ∑ z : ↥P → Fin (Paths.radix b), mass k sw sh d *
    bin (Paths.radix b) (Frame.outcome b (runs k) z) j

theorem chargeEq (k : Pick u b s P) (sw sh : Bool) (d : Fin 4) (S : Finset ℕ) (y : ↥P → Kind) :
    (∏ x, charge sw sh d S (s x.val) (y x) (emit k x)) =
      if out k = y then (∏ e ∈ S, vacantAt (runs k) e) * (mass k sw sh d:ℚ) else 0 := by
  by_cases h : out k = y
  · subst y
    simp only [charge,out,if_true,mass,Nat.cast_prod]
    exact (allMasks (runs k) S (fun x => (unitCost sw sh d (s x.val) (emit k x):ℚ))).symm
  rw [if_neg h]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ x) (if_neg hx)

theorem rankTransform (u b : ℕ) (s : H → Kind) (P : Finset H)
    (sw sh : Bool) (d : Fin 4) (S : Finset ℕ) (y : ↥P → Kind) (j : ℕ) :
    transformed u b (fun x : ↥P => s x.val) sw sh d S y j =
      ∑ k : Pick u b s P, if out k = y then
        (∏ e ∈ S, vacantAt (runs k) e) * (raw k sw sh d j:ℚ) else 0 := by
  have h := ChainMask.grouped (Paths.cap b) (Paths.vec b) (H:=↥P)
    (A:=fun x => Options u b (s x.val)) (fun z i => Paths.bounded b z _)
    (fun x k => channel (move k).run)
    (fun x k => charge sw sh d S (s x.val) (y x) (move k))
    (fun f => bin (Paths.radix b) f j)
  refine h.symm.trans (sum_congr rfl ?_)
  intro k _
  change (∑ z : ↥P → Fin (Paths.radix b), (bin (Paths.radix b)
    (ChainMask.covered (Paths.cap b) (Paths.vec b) (fun x => channel (runs k x)) z) j:ℚ)) *
    (∏ x, charge sw sh d S (s x.val) (y x) (emit k x)) = _
  rw [chargeEq]
  split
  · simp only [raw,sameRank,Nat.cast_sum,Nat.cast_mul,←mul_sum]
    ring
  simp

#print axioms rankTransform
end
end Uniform2754.ChainActive
