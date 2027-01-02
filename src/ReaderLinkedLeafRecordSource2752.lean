import Uniform2752NoncePaidBase
import Uniform2752NonceGrantMessages
import SignLogUpperQueries2752
import HypertreeLeafAnswer

/-! See ReaderLinkedLeafRecordSource2752.md. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf
open _root_.Alias29.Shortage (Ans)

open _root_.Uniform2752.CountScreen (newCT)
open Short2755.Primary.RootGame.FitsCert (Tail)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

namespace Cylinders
variable {J : Type} {l : ℕ} (C : Cylinders J l) (v : J → Ans)

def matchedRecord : Option ((J → Option Ans) × Opp l) :=
  if h : ∃ e : (J → Option Ans) × Opp l, C.success e.1 e.2 ∧ matchesBlock e.1 v
  then some (Classical.choose h) else none

theorem matchedRecord_eq_some_iff (e : (J → Option Ans) × Opp l) :
    C.matchedRecord v = some e ↔ C.success e.1 e.2 ∧ matchesBlock e.1 v := by
  unfold matchedRecord
  split_ifs with found
  · let r := Classical.choose found
    have hr : C.success r.1 r.2 ∧ matchesBlock r.1 v := Classical.choose_spec found
    constructor
    · intro eq
      rw [← Option.some.inj eq]
      exact hr
    · rintro ⟨ok, matchE⟩
      obtain ⟨same, out⟩ := C.common r.1 e.1 r.2 e.2 hr.1 ok
        (fun j x y hx hy => (hr.2 j x hx).symm.trans (matchE j y hy))
      exact congrArg some (Prod.ext same out)
  · constructor
    · intro absent
      cases absent
    · intro hit
      exact (found ⟨e,hit⟩).elim

#print axioms matchedRecord_eq_some_iff
end Cylinders

namespace Step
variable {D : Finset Query} {A : Type} {l : ℕ} {R : RowLayout D A} {H : Set D}
    (s : Step R H l) (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (C : ∀ a, Paid (R.J a) l)
    (a : A) (y : D → Ans)

def chosenRecord : Option (Tri l × (R.J a → Option Ans) × Opp l) := do
  let z ← s.tag hb a y
  let e ← ((C a).successes z.2.1 z.2.2).matchedRecord (fun j => y (R.block a j))
  pure (z.2.1,e.1,e.2)

theorem chosenRecord_of_success {t : Tri l} {c : Fin (newCT (l + 1))}
    {r : R.J a → Option Ans} {o : Opp l}
    (tagged : s.tag hb a y = some (a,t,c))
    (ok : ((C a).successes t c).success r o) (matchR : Cylinders.matchesBlock r (fun j => y (R.block a j))) :
    s.chosenRecord hb C a y = some (t,r,o) := by
  have eq := (((C a).successes t c).matchedRecord_eq_some_iff (fun j => y (R.block a j)) (r,o)).mpr
    ⟨ok,matchR⟩
  simp only [chosenRecord, tagged, Option.bind_eq_bind, Option.bind_some, eq, Option.pure_def]

theorem chosenRecord_transfer (y' : D → Ans)
    (tag : s.tag hb a y = s.tag hb a y')
    {t : Tri l} {r : R.J a → Option Ans} {o : Opp l}
    (hit : s.chosenRecord hb C a y = some (t,r,o))
    (same : ∀ j x, r j = some x → y' (R.block a j) = y (R.block a j)) :
    s.chosenRecord hb C a y' = some (t,r,o) := by
  unfold chosenRecord at hit ⊢
  rw [← tag]
  cases ht : s.tag hb a y with
  | none => simp [ht] at hit
  | some z =>
    rw [ht] at hit
    simp only [Option.bind_eq_bind,Option.bind_some] at hit ⊢
    let B := (C a).successes z.2.1 z.2.2
    cases he : B.matchedRecord (fun j => y (R.block a j)) with
    | none =>
      dsimp only [B] at he
      simp [he] at hit
    | some e =>
      have ok := (B.matchedRecord_eq_some_iff _ e).mp he
      dsimp only [B] at he
      rw [he] at hit
      have eq : (z.2.1,e.1,e.2) = (t,r,o) := Option.some.inj hit
      have er : e.1 = r := congrArg (fun d => d.2.1) eq
      have target := (B.matchedRecord_eq_some_iff (fun j => y' (R.block a j)) e).mpr
        ⟨ok.1,fun j x h => (same j x (er ▸ h)).trans (ok.2 j x h)⟩
      dsimp only [B] at target
      rw [target]
      exact hit

#print axioms chosenRecord_transfer
#print axioms chosenRecord_of_success
end Step
end
end Uniform2752.Reuse.Mask.LogRows

namespace Uniform2752.Reader.PaidCylinder
open ShrincsGolf
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2752 (legacy2752)

open _root_.Alias29.U2752.LogHeap.Logical.Upper (load layerNumber)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom)
open _root_.Uniform2752.Digest (Place)
open _root_.Uniform2752.Reuse.Mask (RowLayout layoutDeep)
open _root_.Uniform2752.Reuse.Mask.LogRows
  (Tri Opp leaves Calls Cylinders Step top suffix taggedInputs)
open Short2755.Primary.RootGame.FitsCert (Tail)
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book layoutDeep

private def firstAt {D : Finset Query} {A : Type} {R : RowLayout D A} {a : A}
    (k : Fin 3) (p : Place) (record : Option (Tri k.val × (R.J a → Option Ans) × Opp k.val))
    (leaf nonce : ℕ) : Option Query := do
  let (t,r,_) ← record
  if h : leaf < 1024 ∧ nonce < 8 then
    let q := (Atom.first ⟨leaf,h.1⟩ ⟨nonce,h.2⟩).query (load (taggedInputs k p t)) k p
    if ∃ j : R.J a, (R.block a j).val = q ∧ (r j).isSome then some q else none
  else none

theorem firstAt_present {D : Finset Query} {A : Type} {R : RowLayout D A} {a : A}
    (k : Fin 3) (p : Place) (t : Tri k.val) (r : R.J a → Option Ans) (b : Opp k.val)
    (f : Fin 1024) (n : Fin 8) (j : R.J a) (x : Ans) (hit : r j = some x)
    (cell : (R.block a j).val =
      (Atom.first f n).query (load (taggedInputs k p t)) k p) :
    firstAt (R := R) (a := a) k p (some (t,r,b)) f.val n.val = some (R.block a j).val := by
  have ok : f.val < 1024 ∧ n.val < 8 := ⟨f.isLt,n.isLt⟩
  have existsJ : ∃ i : R.J a, (R.block a i).val =
      (Atom.first f n).query (load (taggedInputs k p t)) k p ∧ (r i).isSome :=
    ⟨j,cell,by simp [hit]⟩
  simp only [firstAt,Option.bind_eq_bind,Option.bind_some,dif_pos ok]
  rw [if_pos existsJ,cell]

#print axioms firstAt_present

theorem firstAt_support {D : Finset Query} {A : Type} {R : RowLayout D A} {a : A}
    (k : Fin 3) (p : Place) (t : Tri k.val) (r : R.J a → Option Ans) (b : Opp k.val)
    (leaf nonce : ℕ) (q : Query)
    (hit : firstAt (R := R) (a := a) k p (some (t,r,b)) leaf nonce = some q) :
    ∃ j : R.J a, (R.block a j).val = q ∧ ∃ x, r j = some x := by
  simp only [firstAt,Option.bind_eq_bind,Option.bind_some] at hit
  split at hit
  · split at hit
    · rename_i h
      obtain ⟨j,hj,hx⟩ := h
      refine ⟨j,hj.trans (Option.some.inj hit),?_⟩
      cases he : r j with
      | none => simp [he] at hx
      | some x => exact ⟨x,rfl⟩
    · cases hit
  · cases hit

#print axioms firstAt_support

private def nodeAt {D : Finset Query} (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val)) (v : PaidCell D p l → Ans) (leaf : ℕ) : Option (BitVec 129) :=
  if j : leaf < leaves (layerNumber l).val then
    if hit : ∃ e : (PaidCell D p l → Option Ans) × Opp (layerNumber l).val,
      paidHit p l t c e.1 e.2 ∧ Cylinders.matchesBlock e.1 v then
      some (Classical.choose (paidHit_terminalNode (Classical.choose_spec hit).1 ⟨leaf,j⟩))
    else none
  else none

theorem nodeAt_of_terminal {D : Finset Query} {p : Place} {l : Layer}
    {t : Tri (layerNumber l).val} {c : Fin (newCT (layerNumber l).succ.val)}
    {r : PaidCell D p l → Option Ans} {b : Opp (layerNumber l).val}
    {i : Fin (leaves (layerNumber l).val)} {n : BitVec 129}
    (v : PaidCell D p l → Ans) (terminal : PaidTerminalNode p l t c r b i n)
    (matched : Cylinders.matchesBlock r v) :
    nodeAt p l t c v i.val = some n := by
  have ok : paidHit p l t c r b := by
    obtain ⟨h,a,G,qs,z,start,run,cov,eq,opp,_⟩ := terminal
    exact ⟨h,a,G,qs,z,start,run,cov,eq,opp⟩
  have found : ∃ e : (PaidCell D p l → Option Ans) × Opp (layerNumber l).val,
      paidHit p l t c e.1 e.2 ∧ Cylinders.matchesBlock e.1 v := ⟨(r,b),ok,matched⟩
  rw [nodeAt,dif_pos i.isLt,dif_pos found]
  have spec := Classical.choose_spec found
  exact congrArg some (terminal_compatible
    (Classical.choose_spec (paidHit_terminalNode spec.1 i)) terminal
    (fun j x y hx hy => (spec.2 j x hx).symm.trans (matched j y hy)))

#print axioms nodeAt_of_terminal

theorem nodeAt_transfer {D : Finset Query} (p : Place) (l : Layer)
    (t : Tri (layerNumber l).val) (c : Fin (newCT (layerNumber l).succ.val))
    (v v' : PaidCell D p l → Ans) (leaf : ℕ)
    {r : PaidCell D p l → Option Ans} {b : Opp (layerNumber l).val}
    (ok : paidHit p l t c r b) (matchV : Cylinders.matchesBlock r v)
    (same : ∀ j x, r j = some x → v' j = v j) :
    nodeAt p l t c v leaf = nodeAt p l t c v' leaf := by
  have other : Cylinders.matchesBlock r v' :=
    fun j x h => (same j x h).trans (matchV j x h)
  let E := (PaidCell D p l → Option Ans) × Opp (layerNumber l).val
  have atTable : ∀ w : PaidCell D p l → Ans, Cylinders.matchesBlock r w →
      ∃ e : E, paidHit p l t c e.1 e.2 ∧ Cylinders.matchesBlock e.1 w :=
    fun _ h => ⟨(r,b),ok,h⟩
  have unique : ∀ (w : PaidCell D p l → Ans) (h : Cylinders.matchesBlock r w),
      Classical.choose (atTable w h) = (r,b) := by
    intro w h
    have spec := Classical.choose_spec (atTable w h)
    obtain ⟨hr,hb⟩ := paid_common p l t c _ _ _ _ spec.1 ok
      (fun j x y hx hy => (spec.2 j x hx).symm.trans (h j y hy))
    exact Prod.ext hr hb
  unfold nodeAt
  by_cases hl : leaf < leaves (layerNumber l).val
  · rw [dif_pos hl,dif_pos hl,dif_pos (atTable v matchV),dif_pos (atTable v' other)]
    have congrNode : ∀ (e f : E) (h : paidHit p l t c e.1 e.2)
        (k : paidHit p l t c f.1 f.2), e = f →
        Classical.choose (paidHit_terminalNode h ⟨leaf,hl⟩) =
        Classical.choose (paidHit_terminalNode k ⟨leaf,hl⟩) := by
      intro e f h k eq
      cases eq
      rfl
    exact congrArg some (congrNode _ _ (Classical.choose_spec (atTable v matchV)).1
      (Classical.choose_spec (atTable v' other)).1
      ((unique v matchV).trans (unique v' other).symm))
  · simp only [dif_neg hl]

#print axioms nodeAt_transfer

variable {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (input : Input legacy2752.sizes .sign)
    (y : D → Ans)

private abbrev topRecord (t : Fin 412) :=
  (top hb (paidBase hb input)).chosenRecord hb (paidBase hb input).ht2 t y

private abbrev suffixRecord (s : Tail) :=
  (suffix hb (paidBase hb input)).chosenRecord hb (paidBase hb input).ht1 s y

private def suffixAt (tree : ℕ) (ht : tree < 512 * 412) : Tail :=
  (⟨tree % 512,Nat.mod_lt _ (by decide)⟩,⟨tree / 512,by omega⟩)

def paidLeafFirst (layer tree leaf nonce : ℕ) : Option Query :=
  if layer = 2 then
    if ht : tree < 412 then firstAt 2 (0,0,0,⟨tree,ht⟩) (topRecord hb input y ⟨tree,ht⟩) leaf nonce
    else none
  else if layer = 1 then
    if ht : tree < 512 * 412 then
      let s := suffixAt tree ht
      firstAt 1 (0,0,s) (suffixRecord hb input y s) leaf nonce
    else none
  else none

section Stored
attribute [local semireducible] layoutDeep

theorem stored_top (d : Fin 412) (t : Tri 2) (c : Fin (newCT 3))
    (r : PaidCell D (0,0,0,d) .ht2 → Option Ans) (b : Opp 2)
    (tag : (top hb (paidBase hb input)).tag hb d y = some (d,t,c))
    (ok : paidHit (0,0,0,d) .ht2 t c r b)
    (matchR : Cylinders.matchesBlock r (fun j => y j.val))
    (f : Fin 1024) (n : Fin 8) (j : PaidCell D (0,0,0,d) .ht2) (x : Ans)
    (hit : r j = some x)
    (cell : j.val.val = (Atom.first f n).query (load (taggedInputs 2 (0,0,0,d) t)) 2 (0,0,0,d)) :
    paidLeafFirst hb input y 2 d.val f.val n.val = some j.val.val ∧ y j.val = x := by
  refine ⟨?_,matchR j x hit⟩
  have won : topRecord hb input y d = some (t,r,b) :=
    (top hb (paidBase hb input)).chosenRecord_of_success hb (paidBase hb input).ht2 d y
      tag ok matchR
  rw [paidLeafFirst,if_pos rfl,dif_pos d.isLt,won]
  exact firstAt_present (R := (layoutDeep D).top) (a := d) 2 (0,0,0,d) t r b f n j x hit cell

theorem stored_suffix (s : Tail) (t : Tri 1) (c : Fin (newCT 2))
    (r : PaidCell D (0,0,s) .ht1 → Option Ans) (b : Opp 1)
    (tag : (suffix hb (paidBase hb input)).tag hb s y = some (s,t,c))
    (ok : paidHit (0,0,s) .ht1 t c r b)
    (matchR : Cylinders.matchesBlock r (fun j => y j.val))
    (f : Fin 1024) (n : Fin 8) (j : PaidCell D (0,0,s) .ht1) (x : Ans)
    (hit : r j = some x)
    (cell : j.val.val = (Atom.first f n).query (load (taggedInputs 1 (0,0,s) t)) 1 (0,0,s)) :
    paidLeafFirst hb input y 1 (s.1.val + 512*s.2.val) f.val n.val = some j.val.val ∧
      y j.val = x := by
  refine ⟨?_,matchR j x hit⟩
  have won : suffixRecord hb input y s = some (t,r,b) :=
    (suffix hb (paidBase hb input)).chosenRecord_of_success hb (paidBase hb input).ht1 s y
      tag ok matchR
  have small : s.1.val + 512*s.2.val < 512*412 := by omega
  have inverse : suffixAt _ small = s := by
    apply Prod.ext <;> apply Fin.ext <;> simp only [suffixAt] <;> omega
  simp only [paidLeafFirst,show (1 : ℕ) ≠ 2 by decide,if_false,if_true,dif_pos small,inverse,won]
  exact firstAt_present (R := (layoutDeep D).suffix) (a := s) 1 (0,0,s) t r b f n j x hit cell

#print axioms stored_top
#print axioms stored_suffix
end Stored

def paidLeafNode (layer tree leaf : ℕ) : Option (BitVec 129) :=
  if layer = 2 then
    if ht : tree < 412 then
      let d : Fin 412 := ⟨tree,ht⟩
      ((top hb (paidBase hb input)).tag hb d y).bind fun data =>
        nodeAt (0,0,0,d) .ht2 data.2.1 data.2.2 (fun j => y j.val) leaf
    else none
  else if layer = 1 then
    if ht : tree < 512 * 412 then
      let s := suffixAt tree ht
      ((suffix hb (paidBase hb input)).tag hb s y).bind fun data =>
        nodeAt (0,0,s) .ht1 data.2.1 data.2.2 (fun j => y j.val) leaf
    else none
  else none

theorem stored_node_top (d : Fin 412) (t : Tri 2) (c : Fin (newCT 3))
    (r : PaidCell D (0,0,0,d) .ht2 → Option Ans) (b : Opp 2)
    (tag : (top hb (paidBase hb input)).tag hb d y = some (d,t,c))
    {i : Fin (leaves 2)} {node : BitVec 129}
    (terminal : PaidTerminalNode (0,0,0,d) .ht2 t c r b i node)
    (matchR : Cylinders.matchesBlock r (fun j => y j.val)) :
    paidLeafNode hb input y 2 d.val i.val = some node := by
  simp only [paidLeafNode,if_true,dif_pos d.isLt,tag,Option.bind_some]
  exact nodeAt_of_terminal _ terminal matchR

theorem stored_node_suffix (s : Tail) (t : Tri 1) (c : Fin (newCT 2))
    (r : PaidCell D (0,0,s) .ht1 → Option Ans) (b : Opp 1)
    (tag : (suffix hb (paidBase hb input)).tag hb s y = some (s,t,c))
    {i : Fin (leaves 1)} {node : BitVec 129}
    (terminal : PaidTerminalNode (0,0,s) .ht1 t c r b i node)
    (matchR : Cylinders.matchesBlock r (fun j => y j.val)) :
    paidLeafNode hb input y 1 (s.1.val + 512*s.2.val) i.val = some node := by
  have small : s.1.val + 512*s.2.val < 512*412 := by omega
  have inverse : suffixAt _ small = s := by
    apply Prod.ext <;> apply Fin.ext <;> simp only [suffixAt] <;> omega
  simp only [paidLeafNode,show (1 : ℕ) ≠ 2 by decide,if_false,if_true,dif_pos small,inverse,
    tag,Option.bind_some]
  exact nodeAt_of_terminal _ terminal matchR

#print axioms stored_node_top
#print axioms stored_node_suffix


section RowAgreement
attribute [local semireducible] layoutDeep
variable (z : D → Ans)

def RowAgreement (layer tree : ℕ) : Prop :=
  ∀ f n,
    paidLeafFirst hb input y layer tree f n = paidLeafFirst hb input z layer tree f n ∧
    (∀ q, paidLeafFirst hb input y layer tree f n = some q →
      ∃ d : D, d.val = q ∧ y d = z d) ∧
    paidLeafNode hb input y layer tree f = paidLeafNode hb input z layer tree f

theorem agree_top (d : Fin 412) (t : Tri 2) (c : Fin (newCT 3))
    (r : PaidCell D (0,0,0,d) .ht2 → Option Ans) (b : Opp 2)
    (tagY : (top hb (paidBase hb input)).tag hb d y = some (d,t,c))
    (tagZ : (top hb (paidBase hb input)).tag hb d z = some (d,t,c))
    (ok : paidHit (0,0,0,d) .ht2 t c r b)
    (my : Cylinders.matchesBlock r (fun j => y j.val))
    (mz : Cylinders.matchesBlock r (fun j => z j.val)) :
    RowAgreement hb input y z 2 d.val := by
  have ry : topRecord hb input y d = some (t,r,b) :=
    (top hb (paidBase hb input)).chosenRecord_of_success hb (paidBase hb input).ht2 d y
      tagY ok my
  have rz : topRecord hb input z d = some (t,r,b) :=
    (top hb (paidBase hb input)).chosenRecord_of_success hb (paidBase hb input).ht2 d z
      tagZ ok mz
  intro f n
  refine ⟨?_,?_,?_⟩
  · simp only [paidLeafFirst,if_true,dif_pos d.isLt,ry,rz]
  · intro q hit
    simp only [paidLeafFirst,if_true,dif_pos d.isLt,ry] at hit
    obtain ⟨j,eq,x,hx⟩ := firstAt_support (R := (layoutDeep D).top) (a := d)
      2 (0,0,0,d) t r b f n q hit
    exact ⟨j.val,eq,(my j x hx).trans (mz j x hx).symm⟩
  · simp only [paidLeafNode,if_true,dif_pos d.isLt,tagY,tagZ,Option.bind_some]
    exact nodeAt_transfer (0,0,0,d) .ht2 t c (fun j => y j.val) (fun j => z j.val) f ok my
      (fun j x h => (mz j x h).trans (my j x h).symm)

#print axioms agree_top

theorem agree_suffix (s : Tail) (t : Tri 1) (c : Fin (newCT 2))
    (r : PaidCell D (0,0,s) .ht1 → Option Ans) (b : Opp 1)
    (tagY : (suffix hb (paidBase hb input)).tag hb s y = some (s,t,c))
    (tagZ : (suffix hb (paidBase hb input)).tag hb s z = some (s,t,c))
    (ok : paidHit (0,0,s) .ht1 t c r b)
    (my : Cylinders.matchesBlock r (fun j => y j.val))
    (mz : Cylinders.matchesBlock r (fun j => z j.val)) :
    RowAgreement hb input y z 1 (s.1.val + 512*s.2.val) := by
  have ry : suffixRecord hb input y s = some (t,r,b) :=
    (suffix hb (paidBase hb input)).chosenRecord_of_success hb (paidBase hb input).ht1 s y
      tagY ok my
  have rz : suffixRecord hb input z s = some (t,r,b) :=
    (suffix hb (paidBase hb input)).chosenRecord_of_success hb (paidBase hb input).ht1 s z
      tagZ ok mz
  have small : s.1.val + 512*s.2.val < 512*412 := by omega
  have inverse : suffixAt _ small = s := by
    apply Prod.ext <;> apply Fin.ext <;> simp only [suffixAt] <;> omega
  intro f n
  refine ⟨?_,?_,?_⟩
  · simp only [paidLeafFirst,show (1 : ℕ) ≠ 2 by decide,if_false,if_true,dif_pos small,inverse,ry,rz]
  · intro q hit
    simp only [paidLeafFirst,show (1 : ℕ) ≠ 2 by decide,if_false,if_true,dif_pos small,inverse,ry] at hit
    obtain ⟨j,eq,x,hx⟩ := firstAt_support (R := (layoutDeep D).suffix) (a := s)
      1 (0,0,s) t r b f n q hit
    exact ⟨j.val,eq,(my j x hx).trans (mz j x hx).symm⟩
  · simp only [paidLeafNode,show (1 : ℕ) ≠ 2 by decide,if_false,if_true,dif_pos small,inverse,tagY,tagZ,Option.bind_some]
    exact nodeAt_transfer (0,0,s) .ht1 t c (fun j => y j.val) (fun j => z j.val) f ok my
      (fun j x h => (mz j x h).trans (my j x h).symm)

#print axioms agree_suffix

end RowAgreement

theorem leaf_node_of_low (l : Fin 4) (w : BitVec 256) (value : Fin (2 ^ 128))
    (low : (_root_.Alias29.U2752.LeafAnswer.node l w).toNat % 2 ^ 128 = value.val) :
    BitVec.ofNat 129 value.val = _root_.Alias29.U2752.LeafAnswer.node l w := by
  apply BitVec.eq_of_toNat_eq
  have fits : (_root_.Alias29.U2752.LeafAnswer.node l w).toNat < 2 ^ 128 := by
    rw [_root_.Alias29.U2752.LeafAnswer.node_nat]
    exact (_root_.Alias29.U2752.LeafAnswer.bound l w).1.trans (_root_.Alias29.U2752.LeafAnswer.bound l w).2
  rw [Nat.mod_eq_of_lt fits] at low
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show value.val < 2 ^ 129 from by
    have := value.isLt
    omega)]
  exact low.symm

#print axioms paidLeafFirst
#print axioms paidLeafNode
#print axioms leaf_node_of_low
end
end Uniform2752.Reader.PaidCylinder

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf
open CappedWriter (size)
open _root_.Alias29.U2752 (legacy2752)

open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Uniform2752.Reader.PaidCylinder (paidLeafFirst paidLeafNode)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

noncomputable section
set_option autoImplicit false

variable {J Z R : Type} [Fintype Z] [DecidableEq J] [Fintype R] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {D : Finset Query} [MemberTab (Member F T a D R) D]
    (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) (input : Input legacy2752.sizes .sign) (u : Member F T a D R)

def linkedLeafFirst : ℕ → ℕ → ℕ → ℕ → Option Query :=
  paidLeafFirst hb input (MemberTab.tab u)

def linkedLeafNode : ℕ → ℕ → ℕ → Option (BitVec 129) :=
  paidLeafNode hb input (MemberTab.tab u)

#print axioms linkedLeafFirst
#print axioms linkedLeafNode
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
