import SignLogUpperRead2752

namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

section
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

variable {L R : ℕ → List Label} {ys : List Label}

theorem split_path (p : UpPath a j) (ne : a ≠ j) : UpPath a (2*j) ∨ UpPath a (2*j+1) := by
  obtain ⟨k,e⟩ := p
  cases k with
  | zero => exact False.elim (ne (by simpa using e))
  | succ k =>
    rw [pow_succ,← Nat.div_div_eq_div_mul] at e
    by_cases eq : a / 2^k = 2*j
    · exact .inl ⟨k,eq⟩
    · exact .inr ⟨k,by omega⟩

theorem path_lower (p : UpPath a j) : a = j ∨ 2*j ≤ a := by
  by_cases eq : a = j
  · exact .inl eq
  rcases split_path p eq with l | r
  · exact .inr l.le
  · have := r.le
    omega

theorem disjoint_paths (pos : 1 ≤ j) (l : UpPath a (2*j)) (r : UpPath a (2*j+1)) :
    False := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have high := r.le
    have step : ∀ k, UpPath a k → k = a ∨ UpPath (a/2) k := by
      intro k up
      have eq : 2*(a/2)+a%2 = a := by omega
      have h := UpPath.child (A := a/2) (b := a%2) (u := k) (by omega) (by rw [eq]; exact up)
      rwa [eq] at h
    rcases step _ l with e|l'
    · omega
    rcases step _ r with e|r'
    · have := l'.le
      omega
    exact ih _ (by omega) l' r'

theorem paths_below (p : UpPath a j) : UpPath (2*a) j ∧ UpPath (2*a+1) j := by
  constructor <;> apply UpPath.of_parent <;> simpa [show 2*a/2 = a by omega,
    show (2*a+1)/2 = a by omega] using p

noncomputable def stitch (j : ℕ) (ys : List Label) (L R : ℕ → List Label) (a : ℕ) :=
  if a = j then ys else if UpPath a (2*j) then L a else R a

theorem stitch_left (pos : 1 ≤ j) (p : UpPath a (2*j)) : stitch j ys L R a = L a := by
  have := p.le
  rw [stitch,if_neg (by omega : a ≠ j),if_pos p]

theorem stitch_right (pos : 1 ≤ j) (p : UpPath a (2*j+1)) : stitch j ys L R a = R a := by
  have := p.le
  rw [stitch,if_neg (by omega : a ≠ j),if_neg (fun q => disjoint_paths pos q p)]
end

variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

def localLine (l : Layer) (j : ℕ) (left right : List Label) : Line Label :=
  ⟨agrees (LogHeap.modulus l j),left,right⟩

structure Node (l : Layer) (I : Inputs) (h : Hash) (j : ℕ)
    (ys left right : List Label) : Prop where
  pos : 0 < ys.length
  cap : ys.length ≤ capacity l j
  distinct : ys.Nodup
  pairs : j < count l / 2 → ys.length ≤ (localLine l j left right).allPairs.length
  tip : ∀ (H : Heap) s, H.active = j → TipAt l I H s →
    ys[H.top.recs.length]? = some (tipDec l (tipAnswerH l I h H))
  join : ∀ (H : Heap) s a b, H.active = j → MatchAt l I H s a b →
    (localLine l j left right).allPairs[H.top.recs.length]? = some (operands H a b) →
    ys[H.top.recs.length]? = some (OwnerModel.labelDec (h (pairQuery l I H a b)))

def AtNode (l : Layer) (I : Inputs) (h : Hash) (M : ℕ → List Label) (j : ℕ) :=
  Node l I h j (M j) (M (2*j)) (M (2*j+1))

def Part (l : Layer) (I : Inputs) (h : Hash) (j : ℕ) (ys : List Label) : Prop :=
  ∃ M : ℕ → List Label, M j = ys ∧ ∀ a, UpPath a j → a < count l → AtNode l I h M a

variable {L R : ℕ → List Label} {ys left right : List Label}

theorem Part.tip (tip : count l / 2 ≤ j) (node : Node l I h j ys ys ys) :
    Part l I h j ys := by
  refine ⟨fun _ => ys,rfl,?_⟩
  intro a p lt
  have even : count l % 2 = 0 := by cases l <;> decide
  have eq : a = j := by rcases path_lower p with e|e <;> omega
  subst a
  exact node

theorem nodes_below (pos : 1 ≤ j)
    (lefts : ∀ a, UpPath a (2*j) → a < count l → AtNode l I h L a)
    (rights : ∀ a, UpPath a (2*j+1) → a < count l → AtNode l I h R a)
    (p : UpPath a (2*j) ∨ UpPath a (2*j+1)) (hi : a < count l) :
    AtNode l I h (stitch j ys L R) a := by
  unfold AtNode
  rcases p with p|p
  · rw [stitch_left pos p,stitch_left pos (paths_below p).1,stitch_left pos (paths_below p).2]
    exact lefts a p hi
  · rw [stitch_right pos p,stitch_right pos (paths_below p).1,stitch_right pos (paths_below p).2]
    exact rights a p hi

theorem Part.join (pos : 1 ≤ j) (node : Node l I h j ys left right)
    (A : Part l I h (2*j) left) (B : Part l I h (2*j+1) right) : Part l I h j ys := by
  obtain ⟨L,rfl,ls⟩ := A
  obtain ⟨R,rfl,rs⟩ := B
  have eq : stitch j ys L R j = ys := if_pos rfl
  refine ⟨stitch j ys L R,eq,?_⟩
  intro a p hi
  by_cases same : a = j
  · subst a
    rw [AtNode,eq,stitch_left pos (UpPath.self _),stitch_right pos (UpPath.self _)]
    exact node
  · exact nodes_below pos ls rs (split_path p same) hi

theorem parts_root (A : Part l I h 2 left) (B : Part l I h 3 right) :
    ∃ M : ℕ → List Label, M 2 = left ∧ M 3 = right ∧
      ∀ j, 2 ≤ j → j < count l → AtNode l I h M j := by
  obtain ⟨L,rfl,ls⟩ := A
  obtain ⟨R,rfl,rs⟩ := B
  refine ⟨stitch 1 [] L R,stitch_left le_rfl (UpPath.self _),stitch_right le_rfl (UpPath.self _),?_⟩
  intro a two hi
  obtain ⟨k,path,lo,eq⟩ := up_two a two
  have p : UpPath a (2*1) ∨ UpPath a (2*1+1) := by
    rcases (by omega : k = 2 ∨ k = 3) with rfl|rfl
    · exact .inl path
    · exact .inr path
  exact nodes_below (j := 1) le_rfl ls rs p hi

theorem catalog_of_nodes (all : ∀ j, 2 ≤ j → j < count l → AtNode l I h M j)
    (buckets : ∀ j, j = 2 ∨ j = 3 → ∀ k,
      Bounded (LogHeap.modulus l (j/2)) ((M j).take k)) : Catalog l I h M := by
  refine ⟨⟨fun j lo hi => (all j lo hi).pos,fun j lo hi => (all j lo hi).cap,
    fun j lo hi => (all j lo (by omega)).pairs hi⟩,fun j lo hi => (all j lo hi).distinct,
    buckets,?_,?_⟩
  · intro H s tip
    have two : 2 ≤ H.active := by have := tip.tip; have := count_four l; omega
    exact (all _ two tip.here.active.2).tip H s rfl tip
  · intro H s i j pair read
    exact (all _ pair.deep pair.here.active.2).join H s i j rfl pair read

end Alias29.U2752.LogHeap.Logical.Upper
