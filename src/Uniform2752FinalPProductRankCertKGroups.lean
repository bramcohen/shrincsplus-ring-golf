import Uniform2752FinalPProductRankCertCore
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option synthInstance.maxSize 1024
def stepKG (Xt X16t Xs X16s : Int) (sh targetM kLo kHi : Nat) (s : StK)
    (pg : Corner × List (Int × SlotData)) : StK :=
 let pt := pg.1
 let N := shapeRadix sh
 let st := shapeStart sh
 let useMarked := useMarkedOf sh targetM
 let numBases := if useMarked then 5 else 1
 let initBases : List (List Int) := List.replicate numBases (List.replicate (kHi + 1 - kLo) 0)
 let d0 := slotPolysCorner N st pt 0 1
 let gs := pg.2
 let tot' := if pt.cs == 0 then s.1.1
  else addBasisK s.1.1 (towersTotK Xt X16t useMarked targetM kLo kHi pt.cs d0)
 let lt' := if pt.cs == 0 then s.2.1
  else s.2.1 + pt.cs.natAbs * baseBound useMarked targetM d0.2.1 d0.2.2 * towerFactor d0.1 kHi
 let shf' := if pt.cf == 0 || kHi == 0 then s.1.2
  else addBasisK s.1.2 ((gs.foldl (groupStepK Xs X16s useMarked targetM kLo kHi) initBases).map
   fun tw => tw.map (Int.mul pt.cf))
 let ls' := if pt.cf == 0 || kHi == 0 then s.2.2
  else s.2.2 + pt.cf.natAbs * gs.foldl (groupBound useMarked targetM kHi) 0
 ((tot', shf'), (lt', ls'))
def withGroups (sh targetM : Nat) (cs : List Corner) : List (Corner × List (Int × SlotData)) :=
 cs.map fun pt => (pt, maskGroups (shapeRadix sh) (shapeStart sh) pt (masksOf sh targetM))
theorem foldl_stepK_eq_groups (Xt X16t Xs X16s : Int) (sh targetM kLo kHi : Nat)
  (cs : List Corner) (s : StK) :
  cs.foldl (stepK Xt X16t Xs X16s sh targetM kLo kHi) s =
   (withGroups sh targetM cs).foldl (stepKG Xt X16t Xs X16s sh targetM kLo kHi) s := by
 unfold withGroups
 rw [List.foldl_map]
 rfl
theorem masksOf_pos (sh targetM : Nat) (h : 1 ≤ targetM) : masksOf sh targetM = masksOf sh 1 := by
 unfold masksOf
 have h1 : (targetM == 0) = false := by
  cases targetM with
  | zero => exact absurd h (by decide)
  | succ n => rfl
 rw [h1]
 rfl
theorem withGroups_pos (sh targetM : Nat) (h : 1 ≤ targetM) (cs : List Corner) :
  withGroups sh targetM cs = withGroups sh 1 cs := by
 unfold withGroups
 rw [masksOf_pos sh targetM h]
def intEqB : Int → Int → Bool
 | .ofNat a, .ofNat b => Nat.beq a b
 | .negSucc a, .negSucc b => Nat.beq a b
 | _, _ => false
theorem nat_beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
 by_cases h : a = b
 · subst h; simp [Nat.beq_refl]
 · have hf : Nat.beq a b = false := by
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h
   simp [hf, h]
theorem intEqB_eq (a b : Int) : intEqB a b = decide (a = b) := by
 cases a <;> cases b <;>
  simp only [intEqB, nat_beq_eq_decide, Int.ofNat.injEq, Int.negSucc.injEq] <;> simp
def triEqB (a b : Int × Int × Int) : Bool :=
 intEqB a.1 b.1 && intEqB a.2.1 b.2.1 && intEqB a.2.2 b.2.2
theorem triEqB_eq (a b : Int × Int × Int) : triEqB a b = decide (a = b) := by
 obtain ⟨a1, a2, a3⟩ := a
 obtain ⟨b1, b2, b3⟩ := b
 simp only [triEqB, intEqB_eq, Prod.mk.injEq]
 by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;> simp [h1, h2, h3]
def slotEqB (a b : SlotData) : Bool :=
 triEqB a.1 b.1 && triEqB a.2.1 b.2.1 && triEqB a.2.2.1 b.2.2.1 &&
  triEqB a.2.2.2.1 b.2.2.2.1 && triEqB a.2.2.2.2.1 b.2.2.2.2.1 &&
  triEqB a.2.2.2.2.2 b.2.2.2.2.2
theorem slotEqB_eq (a b : SlotData) : slotEqB a b = decide (a = b) := by
 obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
 obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
 simp only [slotEqB, triEqB_eq, Prod.mk.injEq]
 by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;>
  by_cases h4 : a4 = b4 <;> by_cases h5 : a5 = b5 <;> by_cases h6 : a6 = b6 <;>
  simp [h1, h2, h3, h4, h5, h6]
def addGroupB (g : List (Int × SlotData)) (w : Int) (d : SlotData) : List (Int × SlotData) :=
 match g with
 | [] => [(w, d)]
 | (v, e) :: rest => cond (slotEqB e d) ((v + w, e) :: rest) ((v, e) :: addGroupB rest w d)
theorem addGroupB_eq : ∀ (g : List (Int × SlotData)) (w : Int) (d : SlotData),
  addGroupB g w d = addGroup g w d
 | [], _, _ => rfl
 | (v, e) :: rest, w, d => by
    unfold addGroupB addGroup
    rw [slotEqB_eq, addGroupB_eq rest w d]
    by_cases h : e = d <;> simp [h]
def maskGroupsB (N st : Nat) (pt : Corner) (masks : List Nat) : List (Int × SlotData) :=
 masks.foldl (fun g mask => addGroupB g (maskSign mask) (slotPolysCorner N st pt mask uBase)) []
theorem maskGroupsB_eq (N st : Nat) (pt : Corner) (masks : List Nat) :
  maskGroupsB N st pt masks = maskGroups N st pt masks := by
 unfold maskGroupsB maskGroups
 have hf : (fun g mask => addGroupB g (maskSign mask) (slotPolysCorner N st pt mask uBase)) =
   (fun g mask => addGroup g (maskSign mask) (slotPolysCorner N st pt mask uBase)) := by
  funext g mask
  exact addGroupB_eq _ _ _
 rw [hf]
def withGroupsB (sh targetM : Nat) (cs : List Corner) : List (Corner × List (Int × SlotData)) :=
 cs.map fun pt => (pt, maskGroupsB (shapeRadix sh) (shapeStart sh) pt (masksOf sh targetM))
theorem withGroups_eq_B (sh targetM : Nat) (cs : List Corner) :
  withGroups sh targetM cs = withGroupsB sh targetM cs := by
 unfold withGroups withGroupsB
 congr 1
 funext pt
 rw [maskGroupsB_eq]
end Uniform2754.ChainDetailed.Product.RankCert
