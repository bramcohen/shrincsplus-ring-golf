import SignLogHeapSearchDet2752

/-! See SignLogRetainedArchive2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
variable {l : Layer} {I : Inputs} {H G K : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {j k li ri : ℕ} {c : Config}

def eraseLink (r : Rec) : Rec := {r with link := 0}

def coreAt (rs : List Rec) (k : ℕ) := eraseLink (rs.getD k ⟨0,0,0,0,0,0⟩)

def Extends (H K : Heap) : Prop :=
  ∀ j k, k < (H.frame j).recs.length →
    k < (K.frame j).recs.length ∧ coreAt (K.frame j).recs k = coreAt (H.frame j).recs k

theorem Extends.trans (e : Extends H G) (f : Extends G K) : Extends H K := by
  intro j k hk
  obtain ⟨lt,eq⟩ := e j k hk
  obtain ⟨lt',eq'⟩ := f j k lt
  exact ⟨lt',eq'.trans eq⟩

def tipCore (l : Layer) (I : Inputs) (h : Hash) (H : Heap) :=
  let v := tipAnswerH l I h H
  tipRec l v ((LowerFrames.w H.top.recs.length).truncate 32) (tipLabel l H v) 0

def pairCore (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (li ri : ℕ) :=
  pairRec l H li ri (h (pairQuery l I H li ri)) (LogHeap.modulus l (H.active / 2)) 0

def Born (l : Layer) (I : Inputs) (h : Hash) (K : Heap) (j k : ℕ) (r : Rec) : Prop :=
  ∃ H : Heap, ∃ s : MachineState,
    H.active = j ∧ H.top.recs.length = k ∧ Extends H K ∧
    ((TipAt l I H s ∧ r = tipCore l I h H) ∨
      ∃ li ri, MatchAt l I H s li ri ∧ (H.leftRec li).tag = (H.rightRec ri).tag ∧
        r = pairCore l I h H li ri)

def Archive (l : Layer) (I : Inputs) (h : Hash) (H : Heap) : Prop :=
  ∀ j k, k < (H.frame j).recs.length → Born l I h H j k (coreAt (H.frame j).recs k)

def Pending (c : Config) : Prop :=
  match c.phase with
  | .matched li ri => (c.H.leftRec li).tag = (c.H.rightRec ri).tag
  | _ => True

theorem Born.move {r : Rec} (b : Born l I h H j k r) (e : Extends H G) :
    Born l I h G j k r := by
  obtain ⟨K,s,a,d,old,f⟩ := b
  exact ⟨K,s,a,d,old.trans e,f⟩

theorem Archive.empty (e : ∀ j, (H.frame j).recs = []) : Archive l I h H := by
  intro j k hk
  simp [e] at hk

theorem Archive.same (old : Archive l I h H) (eq : ∀ j, (G.frame j).recs = (H.frame j).recs) :
    Archive l I h G := by
  intro j k hk
  rw [eq] at hk ⊢
  exact (old j k hk).move fun j k lt => by rw [eq]; exact ⟨lt,rfl⟩

def amend (rs : List Rec) (f : Rec → Rec) (ix : Option ℕ) :=
  match ix with
  | none => rs
  | some i => rs.set i (f (rs.getD i ⟨0,0,0,0,0,0⟩))

theorem amendLen (rs : List Rec) (f : Rec → Rec) (ix : Option ℕ) :
    (amend rs f ix).length = rs.length := by cases ix <;> simp [amend]

theorem amendCore (rs : List Rec) (f : Rec → Rec) (ix : Option ℕ)
    (keep : ∀ r, eraseLink (f r) = eraseLink r) (k : ℕ) (hk : k < rs.length) :
    coreAt (amend rs f ix) k = coreAt rs k := by
  cases ix with
  | none => rfl
  | some i =>
    unfold coreAt
    rw [amend]
    by_cases e : i = k
    · subst i
      rw [List.getD_eq_getElem _ _ (by simpa using hk),List.getElem_set_self,keep]
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_set_ne e]

theorem Archive.insert (old : Archive l I h H) (f : Rec → Rec) (ix : Option ℕ) (r : Rec)
    (keep : ∀ a, eraseLink (f a) = eraseLink a)
    (other : ∀ j, j ≠ H.active → (G.frame j).recs = (H.frame j).recs)
    (here : (G.frame H.active).recs = amend H.top.recs f ix ++ [r])
    (fresh : Extends H G → Born l I h G H.active H.top.recs.length (eraseLink r)) :
    Archive l I h G := by
  have ext : Extends H G := by
    intro j k hk
    by_cases e : j = H.active
    · subst j
      change k < H.top.recs.length at hk
      rw [here]
      constructor
      · rw [List.length_append,amendLen]; omega
      · have lt : k < (amend H.top.recs f ix).length := by rw [amendLen]; exact hk
        unfold coreAt
        rw [List.getD_eq_getElem?_getD,List.getElem?_append_left lt,← List.getD_eq_getElem?_getD]
        exact amendCore _ _ _ keep k hk
    · rw [other j e]
      exact ⟨hk,rfl⟩
  intro j k hk
  by_cases lt : k < (H.frame j).recs.length
  · rw [(ext j k lt).2]
    exact (old j k lt).move ext
  have eq : j = H.active := by
    by_contra no
    rw [other j no] at hk
    exact lt hk
  subst j
  rw [here,List.length_append,amendLen,List.length_singleton] at hk
  change ¬ k < H.top.recs.length at lt
  have e : k = H.top.recs.length := by omega
  subst k
  rw [here,coreAt,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [amendLen]),
    amendLen,Nat.sub_self]
  exact fresh ext

#print axioms eraseLink
#print axioms coreAt
#print axioms Extends
#print axioms tipCore
#print axioms pairCore
#print axioms Born
#print axioms Archive
#print axioms Pending
#print axioms amend

#print axioms Extends.trans
#print axioms Born.move
#print axioms Archive.empty
#print axioms Archive.same
#print axioms amendLen
#print axioms amendCore
#print axioms Archive.insert
end Alias29.U2752.LogHeap.Logical.Traverse
end
