import SignLogCapChildRealPackets2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

section
(joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open scoped Classical
noncomputable section
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

inductive Below (i : Nat) : Nat → Prop
  | here : Below i i
  | step {k j : Nat} (prior : Below i k) (lo : 2*k ≤ j) (hi : j ≤ 2*k+1) : Below i j

theorem Below.bound (a : Below i j) : i ≤ j := by
  induction a with
  | here => exact le_rfl
  | step _ _ _ ih => omega

theorem Below.trans (a : Below i j) (b : Below j k) : Below i k := by
  induction b with
  | here => exact a
  | step _ lo hi ih => exact .step ih lo hi

theorem Below.parent (a : Below j k) (lo : 2*i ≤ j) (hi : j ≤ 2*i+1) : Below i k :=
  Below.trans (.step .here lo hi) a

theorem separate (pos : 1 ≤ i) (a : Below (2*i) j) (b : Below (2*i+1) j) : False := by
  induction a with
  | here => have := b.bound; omega
  | @step k j prior lo hi ih =>
    cases b with
    | here => have := prior.bound; omega
    | @step r _ other low high =>
      have eq : k = r := by omega
      exact ih (eq.symm ▸ other)

end
end

section
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
(joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open scoped Classical
noncomputable section
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

theorem innerBounds (lo : 2 ≤ j) (hi : j < h.count) :
    2^j.log2 ≤ j ∧ j < 64 ∧ j.log2 < h.value.toNat ∧ h.value.toNat ≤ 6 := by
  have pow : 2^j.log2 ≤ j := Nat.log2_self_le (by omega)
  have width := (Heap.width h).2
  have eq : h.count = 2^h.value.toNat := by cases h <;> rfl
  refine ⟨pow,by omega,?_,by cases h <;> decide⟩
  by_contra bad
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt bad)
  omega

theorem readHeader (x : RowLabel × RowLabel) :
    unpackWord (joinQuery h t j x).2 0 = joinHeader h.value.toNat j.log2 j := by
  unfold joinQuery
  rw [query_word 1 (by decide) _ (by decide)]
  rfl

theorem headerFields (lo : 2 ≤ j) (hi : j < h.count) :
    let w := (joinHeader h.value.toNat j.log2 j).toNat
    w % 2^16 = 1536 ∧ w / 2^28 = h.value.toNat-1-j.log2 ∧
      w / 2^16 % 2^12 = j-2^j.log2 := by
  obtain ⟨pow,small,d,top⟩ := innerBounds lo hi
  simp only [joinHeader,BitVec.toNat_ofNat]
  have off : j - 2^j.log2 < 64 := lt_of_le_of_lt (Nat.sub_le _ _) small
  have sm : 6*2^8 + (h.value.toNat-1-j.log2)*2^28 + (j-2^j.log2)*2^16 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt sm]
  omega

theorem joinIndex (li : 2 ≤ i) (hi : i < h.count) (lj : 2 ≤ j) (hj : j < h.count)
    {x y : RowLabel × RowLabel} (eq : joinQuery h t i x = joinQuery h t j y) :
    i = j := by
  have e := readHeader (h := h) (t := t) (j := i) x
  rw [eq,readHeader] at e
  obtain ⟨_,di,oi⟩ := headerFields li hi
  obtain ⟨_,dj,oj⟩ := headerFields lj hj
  rw [e] at dj oj
  have bi := innerBounds li hi
  have bj := innerBounds lj hj
  have d : i.log2 = j.log2 := by omega
  have off := oi.symm.trans oj
  have e := Nat.sub_add_cancel bi.1
  rw [off,d,Nat.sub_add_cancel bj.1] at e
  exact e.symm

end
end

section
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
(joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders (width)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open scoped Classical
noncomputable section
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open ShrincsGolfCandidate.S2795.Machine.Base (nat_lor_eq_add_of_shift)
open Alias29.U2752.LogCap.OwnerStart (Source Start)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)

def Position (t : MachineState) : Prop := (t.getMem 4320).toNat < 2^48

theorem position {z tr s : MachineState} {mark : Mark} {p : Place} {fs : History Place}
    (src : Source z tr g mark fs i j p s) (start : Start z tr g mark fs i j p s t) :
    Position t := by
  have f := (sourceControlData src start).2
  unfold Position
  rw [f.pos]
  exact (SignerLog.Keys.pos_lt p).trans (by decide)

theorem tipTag (h : Height) (g : Hash) (t : MachineState) (j k : Nat) :
    (unpackWord (tipQuery h g t j k).2 0).toNat % 2^16 = 1280 := by
  unfold tipQuery
  dsimp only
  rw [query_word 1 (by decide) _ (by decide)]
  simp only [tipWords,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.or_mod_two_pow,
    Nat.shiftLeft_eq]
  rw [show ∀ a : Nat, a * 2^40 % 2^64 % 2^16 = 0 from fun a => by omega,
      show ∀ a : Nat, a * 2^41 % 2^64 % 2^16 = 0 from fun a => by omega]
  rfl

theorem tipOwner (pos : Position t) (hi : j < 2*h.count) (g : Hash) (k : Nat) :
    (unpackWord (tipQuery h g t j k).2 1).toNat =
      (t.getMem 4320).toNat + (j-h.count)*2^48 := by
  have w := (Heap.width h).2
  unfold Position at pos
  unfold tipQuery
  dsimp only
  rw [query_word 1 (by decide) _ (by decide)]
  simp only [tipWords,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show j-h.count < 2^64 by omega),
    Nat.mod_eq_of_lt (show (j-h.count) <<< 48 < 2^64 by rw [Nat.shiftLeft_eq]; omega),
    nat_lor_eq_add_of_shift pos]

end
end

section
(joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open scoped Classical
noncomputable section
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

def AtSite (h : Height) (g : Hash) (t : MachineState) (j : Nat) (q : Query) : Prop :=
  (2 ≤ j ∧ j < h.count ∧ ∃ x, joinQuery h t j x = q) ∨
  (h.count ≤ j ∧ j < 2*h.count ∧ ∃ k, tipQuery h g t j k = q)

theorem unlike (lo : 2 ≤ i) (hi : i < h.count) (x : RowLabel × RowLabel) :
    joinQuery h t i x ≠ tipQuery h g t j k := by
  intro eq
  have tag := tipTag h g t j k
  rw [← eq,readHeader] at tag
  have := (headerFields lo hi).1
  omega

theorem AtSite.unique {q : Query} (pos : Position t)
    (a : AtSite h g t i q) (b : AtSite h g t j q) : i = j := by
  rcases a with ⟨li,hi,x,rfl⟩ | ⟨li,hi,n,rfl⟩ <;>
    rcases b with ⟨lj,hj,y,e⟩ | ⟨lj,hj,m,e⟩
  · exact joinIndex li hi lj hj e.symm
  · exact absurd e.symm (unlike li hi x)
  · exact absurd e (unlike lj hj y)
  · have s := tipOwner pos hj g m
    rw [e,tipOwner pos hi] at s
    omega

def Scoped (h : Height) (g : Hash) (t : MachineState) (i : Nat) (R : Set Query) : Prop :=
  ∀ q ∈ R, ∃ j, Below i j ∧ AtSite h g t j q

theorem siblings {A B : Set Query} (pos : Position t) (lo : 1 ≤ i)
    (a : Scoped h g t (2*i) A) (b : Scoped h g t (2*i+1) B) : Disjoint A B := by
  apply Set.disjoint_left.mpr
  intro q qa qb
  obtain ⟨j,l,u⟩ := a q qa
  obtain ⟨k,r,v⟩ := b q qb
  have e := AtSite.unique pos u v
  subst k
  exact separate lo l r

end
end

section
(joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders (TreeModel)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open scoped Classical
noncomputable section
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

structure Node (h : Height) (g : Hash) (t : MachineState) (i : Nat) where
  model : TreeModel Query RowLabel
  inside : Scoped h g t i model.region

def leafNode (a : TipUnique h g t) (lo : h.count ≤ i) (hi : i < 2*h.count) :
    Node h g t i where
  model := TreeModel.singleTip ((childLayout h).cap i) (tipEmbed a lo hi) decodeLabel decode_low
  inside := by
    intro q eq
    change q ∈ Set.range (tipEmbed a lo hi) at eq
    obtain ⟨k,rfl⟩ := eq
    exact ⟨i,.here,.inr ⟨lo,hi,k.val,rfl⟩⟩

variable {A B : Set Query}

theorem children (a : Scoped h g t (2*i) A) (b : Scoped h g t (2*i+1) B) :
    ∀ q ∈ A ∪ B, ∃ j, Below i j ∧ 2*i ≤ j ∧ AtSite h g t j q := by
  intro q mem
  rcases mem with l|r
  · obtain ⟨j,path,site⟩ := a q l
    exact ⟨j,path.parent le_rfl (by omega),path.bound,site⟩
  · obtain ⟨j,path,site⟩ := b q r
    exact ⟨j,path.parent (by omega) le_rfl,(Nat.le_succ _).trans path.bound,site⟩

theorem skipParent (pos : Position t) (lo : 2 ≤ i) (hi : i < h.count)
    (a : Scoped h g t (2*i) A) (b : Scoped h g t (2*i+1) B) :
    Disjoint (A ∪ B) (Set.range (joinEmbed h t i)) := by
  apply Set.disjoint_left.mpr
  intro q mem e
  obtain ⟨x,rfl⟩ := e
  obtain ⟨j,_,low,site⟩ := children a b _ mem
  have eq := AtSite.unique (j := i) pos site (.inl ⟨lo,hi,x,rfl⟩)
  omega

theorem includeParent (lo : 2 ≤ i) (hi : i < h.count)
    (a : Scoped h g t (2*i) A) (b : Scoped h g t (2*i+1) B) :
    Scoped h g t i ((A ∪ B) ∪ Set.range (joinEmbed h t i)) := by
  intro q mem
  rcases mem with below|own
  · obtain ⟨j,path,_,site⟩ := children a b _ below
    exact ⟨j,path,site⟩
  · obtain ⟨x,rfl⟩ := own
    exact ⟨i,.here,.inl ⟨lo,hi,x,rfl⟩⟩

end
end

section
(joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders (TreeModel)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open scoped Classical
noncomputable section
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open Lazy (sameTag)

structure Data (h : Height) (g : Hash) (t : MachineState) where
  pos : Position t
  tips : TipUnique h g t
  threshold : Nat → Nat

variable (a : Data h g t)

def Data.old (i : Nat) : Nat :=
  min (if i < 4 then 9667 else a.threshold i) ((childLayout h).cap i)

theorem Data.fits (i : Nat) : a.old i ≤ (childLayout h).cap i := Nat.min_le_right _ _

def Data.branch (lo : 2 ≤ i) (hi : i < h.count)
    (l : Node h g t (2*i)) (r : Node h g t (2*i+1)) : Node h g t i where
  model := TreeModel.joinNode (sameTag (rowTag h i)) (a.old i) ((childLayout h).cap i)
    (a.fits i) l.model r.model (siblings a.pos (by omega) l.inside r.inside)
    (joinEmbed h t i) (skipParent a.pos lo hi l.inside r.inside) decodeLabel decode_low
  inside := includeParent lo hi l.inside r.inside

def Data.node (a : Data h g t) (i : Nat) (lo : 2 ≤ i) (hi : i < 2*h.count) : Node h g t i :=
  if mid : i < h.count then
    a.branch lo mid (a.node (2*i) (by omega) (by omega))
      (a.node (2*i+1) (by omega) (by omega))
  else leafNode a.tips (Nat.le_of_not_gt mid) hi
termination_by 2*h.count - i
decreasing_by all_goals omega

theorem minLeaves (h : Height) : 4 ≤ h.count := by cases h <;> decide

def Data.rows (i : Nat) : TreeModel Query RowLabel :=
  if valid : 2 ≤ i ∧ i < 2*h.count then (a.node i valid.1 valid.2).model
  else (a.node 2 (by decide) (by have := minLeaves h; omega)).model

theorem Data.rows_eq (lo : 2 ≤ i) (hi : i < 2*h.count) :
    a.rows i = (a.node i lo hi).model := by
  rw [Data.rows,dif_pos ⟨lo,hi⟩]

end
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
