import SignLogCapNondraw2752
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
section
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

inductive Shape where
  | leaf (n : ℕ)
  | step (s : Shape)
  | join (bits old cap : ℕ) (s : Shape)

def chain (s : Shape) := Shape.step (.step (.step (.step (.step (.step (.step s))))))

def ownerSide (u : ℕ) : Shape :=
  let quarter := chain (.leaf 5)
  let h := if u = 16 then 25 else if u = 32 then 17 else 15
  let half := chain (.join 0 h h quarter)
  let tip := if u = 16 then 616 else if u = 32 then 274 else 211
  let leaf := Shape.join 0 tip tip half
  let low := if u = 16 then leaf else if u = 32 then .join 8 162 162 leaf
    else .join 4 162 162 (.join 8 77 77 leaf)
  .join 9 9667 12250 (.join 9 2319 2640 (.join (if u = 16 then 8 else 4) 1183 1250 low))

def Shape.old : Shape → ℕ
  | .leaf n => n
  | .step s => s.old
  | .join _ n _ _ => n

def Shape.cap : Shape → ℕ
  | .leaf n => n
  | .step s => s.cap
  | .join _ _ n _ => n

def Shape.slots : Shape → ℕ
  | .leaf n => n
  | .step s => s.slots + s.cap
  | .join _ _ n s => s.slots + s.slots + n

def Shape.base : Shape → List (ℕ × ℕ)
  | .leaf _ => []
  | .step s => s.base
  | .join b _ _ s => (b,s.old) :: s.base

def Shape.extra : Shape → List (ℕ × ℕ)
  | .leaf _ => []
  | .step s => s.extra
  | .join b o n s => if o = n then [] else (b,s.cap) :: s.extra

theorem side_slots {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    (ownerSide u).slots + (ownerSide u).slots ≤ 89220 := by
  rcases hu with rfl | rfl | rfl <;> decide +kernel

theorem side_base {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    (ownerSide u).base = (profile u).tail := by
  rcases hu with rfl | rfl | rfl <;> rfl

theorem side_extra {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    (ownerSide u).extra = (extraOwner u).tail := by
  rcases hu with rfl | rfl | rfl <;> rfl

structure Fits {Q V : Type} (M : TreeModel Q V) (s : Shape) : Prop where
  slots : M.T = s.slots
  old : M.oldCap = s.old
  cap : M.newCap = s.cap
  base : ∀ {N : ℕ} (e : Fin M.T ↪ Fin N),
    Owner s.old s.base (fun ω : Fin N → Ans => M.oldShort (ω ∘ e))
  extra : ∀ {N : ℕ} (e : Fin M.T ↪ Fin N),
    Owner s.cap s.extra (fun ω : Fin N → Ans =>
      ∃ xs, M.evalSlot (ω ∘ e) = some xs ∧ xs.length < s.cap)

theorem events {Q V : Type} [Fintype Q] [DecidableEq Q]
    (M : RootModel Q V 0) {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (left : Fits M.left (ownerSide u)) (right : Fits M.right (ownerSide u)) :
    CapEvents 0 M.rootOf M.ovfOf := by
  have count : M.T ≤ 89220 := by
    change M.left.T + M.right.T ≤ _
    rw [left.slots,right.slots]
    exact side_slots hu
  have rep : M.allRepPairs.card ≤ 2^40 := by
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul count count).trans (by decide +kernel)
  apply M.capEvents_owner hu rep
  · rw [← side_base hu]
    exact left.base M.eL
  · rw [← side_base hu]
    exact right.base M.eR
  · rw [← side_extra hu]
    exact left.extra M.eL
  · rw [← side_extra hu]
    exact right.extra M.eR
end
section
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {Q V : Type} [DecidableEq V] {s : Shape}

theorem leaf (n : ℕ) (pkt : Fin n ↪ Q) (dec : Ans → V)
    (low : ∀ a b, dec a = dec b → lowBits 119 a = lowBits 119 b) :
    Fits (TreeModel.singleTip n pkt dec low) (.leaf n) where
  slots := rfl
  old := rfl
  cap := rfl
  base e := Owner.empty _ _ (fun _ h => h)
  extra e := TreeModel.unchanged_extraShort_empty (TreeModel.singleTip n pkt dec low) e

theorem step {M : TreeModel Q V} (child : Fits M s)
    (same : s.old = s.cap) (done : s.extra = [])
    (pkt : V ↪ Q) (away : Disjoint M.region (Set.range pkt)) (dec : Ans → V)
    (low : ∀ a b, dec a = dec b → lowBits 119 a = lowBits 119 b) :
    Fits (TreeModel.unaryStep M pkt away dec low) (.step s) where
  slots := by
    change M.T + M.newCap = s.slots + s.cap
    rw [child.slots,child.cap]
  old := child.old
  cap := child.cap
  base e := child.base ((embAddLeft M.T M.newCap).trans e)
  extra e := by
    let A := TreeModel.unaryStep M pkt away dec low
    have bound : A.oldCap = s.cap := child.old.trans same
    rw [Shape.extra,done,Shape.cap,← bound]
    exact TreeModel.unchanged_extraShort_empty A e

theorem join {L R : TreeModel Q V} (left : Fits L s) (right : Fits R s)
    {b : ℕ} (hb : b ≤ 256) (agree : V → V → Bool)
    (o n : ℕ) (le : o ≤ n)
    (matchBits : ∀ a d : Ans,
      agree (L.outDec a) (R.outDec d) = decide (lowBits b a = lowBits b d))
    (apart : Disjoint L.region R.region) (pkt : V × V ↪ Q)
    (away : Disjoint (L.region ∪ R.region) (Set.range pkt))
    (dec : Ans → V) (low : ∀ a d, dec a = dec d → lowBits 119 a = lowBits 119 d) :
    Fits (TreeModel.joinNode agree o n le L R apart pkt away dec low) (.join b o n s) where
  slots := by
    change L.T + R.T + n = s.slots + s.slots + n
    rw [left.slots,right.slots]
  old := rfl
  cap := rfl
  base e := TreeModel.joinNode_oldShort_owner hb agree o n le L R
    (Nat.le_of_eq left.old.symm) (Nat.le_of_eq right.old.symm) matchBits apart pkt away dec low e (left.base _) (right.base _)
  extra e := by
    rw [Shape.extra,Shape.cap]
    split
    · rename_i same
      subst n
      exact TreeModel.unchanged_extraShort_empty
        (TreeModel.joinNode agree o o le L R apart pkt away dec low) e
    · exact TreeModel.joinNode_extraShort_owner hb agree o n le le_rfl L R
        (Nat.le_of_eq left.cap.symm) (Nat.le_of_eq right.cap.symm) matchBits apart pkt away dec low e (left.extra _) (right.extra _)
end
section
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {Q V W : Type} {s : Shape}

theorem narrow {A B : Type} {xs : List A} (f : A → B) (g : B → A)
    (back : ∀ x ∈ xs, g (f x) = x) (nd : xs.Nodup) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ nd
  intro a b ha hb ne e
  exact ne ((back a ha).symm.trans ((congrArg g e).trans (back b hb)))

variable (M : TreeModel Q V) (f : V → W) (g : W → V)
    (back : ∀ a, g (f (M.outDec a)) = M.outDec a)

def recode (M : TreeModel Q V) (f : V → W) (g : W → V)
    (back : ∀ a, g (f (M.outDec a)) = M.outDec a) : TreeModel Q W where
  T := M.T
  oldCap := M.oldCap
  newCap := M.newCap
  old_le_new := M.old_le_new
  region := M.region
  evalPhys z := (M.evalPhys z).map (List.map f)
  evalSlot ω := (M.evalSlot ω).map (List.map f)
  ask := M.ask
  outSlot := M.outSlot
  outDec a := f (M.outDec a)
  low119 a b e := M.low119 a b ((back a).symm.trans ((congrArg g e).trans (back b)))
  causal := M.causal
  in_region := M.in_region
  always_fresh := M.always_fresh
  coupled_eq z ω agree := congrArg (Option.map (List.map f)) (M.coupled_eq z ω agree)
  slot_spec ω ys eq := by
    obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨nd,lo,hi⟩ := M.slot_spec ω xs h
    rw [List.length_map]
    refine ⟨narrow f g ?_ nd,lo,hi⟩
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [M.slot_entry ω xs k hk h]
    exact back _
  slot_entry ω ys k hk eq := by
    obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [List.getElem_map]
    exact congrArg f (M.slot_entry ω xs k (by simpa using hk) h)
  oldShort := M.oldShort
  repPairs := M.repPairs
  rep_sep := M.rep_sep
  fail_cover ω noneSeen := M.fail_cover ω (Option.map_eq_none_iff.mp noneSeen)

theorem recode_fits (ok : Fits M s) : Fits (recode M f g back) s where
  slots := ok.slots
  old := ok.old
  cap := ok.cap
  base e := ok.base e
  extra e := by
    have eq : (fun ω => ∃ xs, (recode M f g back).evalSlot (ω ∘ e) = some xs ∧
        xs.length < s.cap) =
        (fun ω => ∃ xs, M.evalSlot (ω ∘ e) = some xs ∧ xs.length < s.cap) := by
      funext ω
      apply propext
      constructor
      · rintro ⟨ys,he,lt⟩
        change (M.evalSlot (ω ∘ e)).map (List.map f) = some ys at he
        obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp he
        exact ⟨xs,h,by simpa using lt⟩
      · rintro ⟨xs,h,lt⟩
        exact ⟨xs.map f,Option.map_eq_some_iff.mpr ⟨xs,h,rfl⟩,by simpa using lt⟩
    rw [eq]
    exact ok.extra e
end
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
