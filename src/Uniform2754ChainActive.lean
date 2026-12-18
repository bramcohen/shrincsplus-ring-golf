import Uniform2754ChainHistoryGroupCounted
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

def extra (sw sh : Bool) (d : Fin 4) (c : Kind) (j : ℕ) : ℕ :=
  match c with
  | .one | .two => 0
  | .older => if sw ∧ j=0 then 2 else 1
  | .fresh => if sh then spike d j else 1
  | _ => 1

def unitCost (sw sh : Bool) (d : Fin 4) (c : Kind) (r : Paired.Choice) : ℕ :=
  if c=.center then (r.shape.atom 1).copies
  else (r.shape.atom 1).copies / 2 * extra sw sh d c r.shape.first

def traits (ctr : Bool) (r : Run) : Bool :=
  (r.atSlot 0).central == ctr && (r.toll == if ctr then 0 else 1) &&
    (ctr || (r.atom 1).copies % 2 == 0)

theorem traitTest (i : ℕ) (hi : i ≤ 4) :
    rootRuns.all (traits true) = true ∧
    (activeRuns i false ++ activeRuns i true).all (traits false) = true := by
  interval_cases i <;> decide +kernel

theorem assigned {u b : ℕ} {c : Kind} {r : Paired.Choice} (hr : r ∈ choices u b c)
    (on : r.shape ≠ .dark) :
    r.shape = r.run ∧ ((r.run.atSlot 0).central=true ↔ c=.center) ∧
    (r.run.toll=1 ↔ c≠.center) ∧ (c≠.center → (r.shape.atom 1).copies % 2 = 0) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  have t := traitTest (starts u b) (by unfold starts; split_ifs <;> decide)
  split at ha
  case isTrue h =>
    have x := List.all_eq_true.mp t.1 a ha
    simp [traits] at x
    simp [Paired.Choice.run,Paired.Choice.shape,h,x]
  case isFalse h =>
    rcases List.mem_cons.mp ha with rfl|ha
    · contradiction
    have x := List.all_eq_true.mp t.2 a ha
    simp [traits] at x
    simp [Paired.Choice.run,Paired.Choice.shape,h,x]

theorem normalized (sw sh : Bool) (d : Fin 4) (c : Kind) (r : Paired.Choice)
    (on : r.shape ≠ .dark) (even : c ≠ .center → (r.shape.atom 1).copies % 2 = 0) :
    localCost sw sh d c r = (unitCost sw sh d c r : ℚ)/(if c=.center then 16 else 32768) := by
  rw [localCost,if_neg on,unitCost]
  by_cases h : c=.center
  · simp [h,normalizedRate]
  have m := even h
  have a : ((r.shape.atom 1).copies:ℚ) = (((r.shape.atom 1).copies / 2:ℕ):ℚ)*2 := by
    exact_mod_cast (show (r.shape.atom 1).copies = (r.shape.atom 1).copies / 2 * 2 by omega)
  rw [if_neg h,if_neg h,a,Nat.cast_mul]
  cases c <;> simp [normalizedRate,extra] at h ⊢ <;> (try split_ifs) <;> norm_num <;> ring

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

theorem productCost (k : Group.Pick u b s P) (sw sh : Bool) (d : Fin 4) {n m : ℕ}
    (hn : (univ.filter fun j : ↥P => s j.val = .center).card = n) (hm : P.card=n+m) :
    (∏ j : ↥P, localCost sw sh d (s j.val) (emit k j)) =
      ((∏ j : ↥P, unitCost sw sh d (s j.val) (emit k j)):ℕ)/(16^n*32768^m : ℚ) := by
  have e (j : ↥P) := normalized sw sh d (s j.val) (emit k j) (k j).property
    (assigned (u:=u) (b:=b) (c:=s j.val) (r:=emit k j) (List.get_mem ..) (k j).property).2.2.2
  simp_rw [e]
  rw [prod_div_distrib,Nat.cast_prod]
  have f : (univ.filter fun j : ↥P => ¬s j.val = .center).card = m := by
    have z := card_filter_add_card_filter_not (s:=univ) (fun j : ↥P => s j.val=.center)
    rw [hn,card_univ,Fintype.card_coe,hm] at z; omega
  rw [prod_ite,prod_const,prod_const,hn,f]

#print axioms productCost
end
end Uniform2754.ChainActive
