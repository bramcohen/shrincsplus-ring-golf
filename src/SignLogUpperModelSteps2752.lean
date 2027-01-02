import SignLogUpperRead2752
namespace Alias29.U2752.LogHeap.Logical.Upper
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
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
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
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
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Uniform2752.CapRowBounds (rowMod)
open UpperModel (agreeAt)
variable {Q : Type} {k : Fin 4}

theorem agrees_eq (m : ℕ) (pos : 0 < m) (small : m ≤ 512) : agrees m = agreeAt m := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [agrees,beq_iff_eq,agreeAt,decide_eq_true_eq]
  change color m x = color m y ↔ shade m x = shade m y
  constructor
  · intro e
    have nx := shade_lt x pos
    have ny := shade_lt y pos
    have h := congrArg BitVec.toNat e
    simp only [color,BitVec.toNat_ofNat] at h
    omega
  · intro e
    rw [color,color,e]

theorem root_test (mod : LogHeap.modulus l 1 = rowMod k.val) :
    agrees (LogHeap.modulus l 1) = rootAgree k := by
  have bounds := modulus_root l
  rw [agrees_eq _ bounds.1 (by omega),mod]
  rfl

def AtTree (l : Layer) (I : Inputs) (h : Hash) (z : Q → Ans) (j : ℕ)
    (T : TreeModel Q Label) : Prop :=
  ∀ ys, T.evalPhys z = some ys → Part l I h j ys

theorem root_lists [DecidableEq Q] (T : RootModel Q Label k) (z : Q → Ans)
    (mod : LogHeap.modulus l 1 = rowMod k.val) (idLabel : ∀ x, T.toLabel x = x)
    (left : AtTree l I h z 2 T.left) (right : AtTree l I h z 3 T.right)
    (good : (T.rootOf z).Good k) (safe : ¬ T.ovfOf z) :
    ∃ M, Catalog l I h M ∧ (T.rootOf z).order k <+: (line l M 1).allPairs.map pack := by
  obtain ⟨L,R,hl,hr,_,_,_,_,_,_,_,_,_,_,_,_,_,order,_,_⟩ := T.good_descendants z good
  obtain ⟨M,ml,mr,all⟩ := parts_root (left L hl) (right R hr)
  have ident (xs : List Label) : xs.map T.toLabel = xs := by
    have eq : (fun x => T.toLabel x) = id := funext idLabel
    rw [show (⇑T.toLabel) = id from eq,List.map_id]
  refine ⟨M,catalog_of_nodes all ?_,?_⟩
  · intro j child m
    have one : j / 2 = 1 := by omega
    rw [one,mod]
    intro b hb
    have limits := T.not_ovf_prefix_bucket_le z safe hl hr b hb m
    rw [ident,ident] at limits
    rcases child with rfl|rfl
    · rw [ml]; exact limits.1
    · rw [mr]; exact limits.2
  · have eq : line l M 1 = ⟨rootAgree k,L,R⟩ := by
      change Line.mk (agrees (LogHeap.modulus l 1)) (M 2) (M 3) = _
      rw [root_test mod,ml,mr]
    rw [eq,order,ident,ident]
    exact List.take_prefix _ _
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Uniform2752.Digest (Place)
open UpperModel (Kit Atom Built AtPos combine full single double shortDec short_low firstAt twiceAt)
open OwnerModel (lhs rhs labelDec label_low)
open LowerFrames (leafIndex)
variable {p : Place} {Q : Type} {z : Q → Ans} {site : Fin 1024}

def Models (l : Layer) (j : ℕ) {s : UpperModel.Shape} {dec : Ans → Label}
    (K : Kit s dec) (name : K.Port ↪ Atom) : Prop :=
  ∀ {Q : Type} (z : Q → Ans) (e : K.Port ↪ Q) (I : Inputs) (p : Place) (h : Hash),
    Loaded l I p →
    (∀ x, z (e x) = h ((name x).query (load I) (layerNumber l) p)) →
    AtTree l I h z j (K.build e).tree

theorem tip_part (tip : count l / 2 ≤ j) (pos : 0 < n) (cap : capacity l j = n)
    (f : Fin n → Label) (nd : (List.ofFn f).Nodup)
    (read : ∀ (H : Heap) s, H.active = j → TipAt l I H s → ∀ k : Fin n,
      k.val = H.top.recs.length → f k = tipDec l (tipAnswerH l I h H)) :
    Part l I h j (List.ofFn f) := by
  apply Part.tip tip
  refine ⟨by rw [List.length_ofFn]; exact pos,by rw [List.length_ofFn,cap],nd,
    fun bad => (Nat.not_lt_of_le tip bad).elim,?_,?_⟩
  · intro H s eq a
    have room := a.room
    rw [eq,cap] at room
    rw [List.getElem?_ofFn,dif_pos room,read H s eq a _ rfl]
  · intro H s i k eq a
    have lt := a.join
    rw [eq] at lt
    exact (Nat.not_lt_of_le tip lt).elim

theorem site_leaf (a : TipAt l I H s) (eq : H.active = j)
    (idx : site.val = leafIndex l j) : leaf a = site := by
  apply Fin.ext
  change leafIndex l H.active = site.val
  rw [eq,idx]

theorem models_single (tip : count l / 2 ≤ j) (cap : capacity l j = 8)
    (idx : site.val = leafIndex l j) (zero : layerNumber l = 0) :
    Models l j single (firstAt (Nat.le_refl 8) site) := by
  intro Q z e I p h loaded read ys eval
  obtain ⟨rfl,nd⟩ := (TreeModel.singleTip_evalPhys_eq_some 8 e labelDec label_low z ys).mp eval
  apply tip_part tip (by decide : 0 < 8) cap _ nd
  intro H s eq a k len
  have nonce_eq : nonce a = UpperModel.nonce (Nat.le_refl 8) k := Fin.ext len.symm
  rw [tip_answer loaded a h,site_leaf a eq idx,nonce_eq]
  change labelDec (z (e k)) = _
  rw [read k,tipDec,if_pos zero,readTip]
  simp only [if_pos zero]
  rfl

theorem models_double (le : n ≤ 8) (pos : 0 < n) (tip : count l / 2 ≤ j)
    (cap : capacity l j = n) (idx : site.val = leafIndex l j) (nz : layerNumber l ≠ 0) :
    Models l j (double n) (twiceAt le site) := by
  intro Q z e I p h loaded read ys eval
  let pkt := fun (k : Fin n) (v : Ans) => rhs e (k,v)
  have inj : ∀ k j a b, pkt k a = pkt j b → k = j :=
    fun _ _ _ _ eq => congrArg Prod.fst ((rhs e).injective eq)
  have disj : ∀ k j a, lhs e k ≠ pkt j a := by
    intro k j v eq
    have bad : Sum.inl k = (Sum.inr (j,v) : Fin n ⊕ (Fin n × Ans)) := e.injective eq
    cases bad
  obtain ⟨rfl,nd⟩ := (TreeModel.doubleTip_evalPhys_eq_some n (lhs e) pkt inj disj
    shortDec short_low z ys).mp eval
  apply tip_part tip pos cap _ nd
  intro H s eq a k len
  have nonce_eq : nonce a = UpperModel.nonce le k := Fin.ext len.symm
  rw [tip_answer loaded a h,site_leaf a eq idx,nonce_eq]
  change shortDec (z (e (.inr (k,z (e (.inl k)))))) = _
  rw [read (.inl k),read (.inr (k,_)),tipDec,if_neg nz,readTip]
  simp only [if_neg nz]
  rfl
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Uniform2752.Digest (Place)
open UpperModel (Kit Atom Built AtPos combine full single double shortDec short_low firstAt twiceAt)
open OwnerModel (lhs rhs labelDec label_low)
open LowerFrames (leafIndex)
variable {p : Place} {Q : Type} {z : Q → Ans} {site : Fin 1024}
open UpperModel (Fits pair)

variable {agree : Label → Label → Bool} {o d m : ℕ}

theorem join_part (two : 2 ≤ a) (hi : a < count l / 2)
    (pos : 0 < o) (le : o ≤ n) (cap : capacity l a = n)
    (test : agrees (LogHeap.modulus l a) = agree)
    {L R : TreeModel Q Label} (left : AtTree l I h z (2*a) L)
    (right : AtTree l I h z (2*a+1) R) (apart : Disjoint L.region R.region)
    (pkt : Label × Label ↪ Q) (away : Disjoint (L.region ∪ R.region) (Set.range pkt))
    (read : ∀ (H : Heap) s i j, H.active = a → MatchAt l I H s i j →
      z (pkt (operands H i j)) = h (pairQuery l I H i j)) :
    AtTree l I h z a (TreeModel.joinNode agree o n le L R apart pkt away labelDec label_low) := by
  intro ys eval
  obtain ⟨xs,rs,lh,rh,eq,nd,lower⟩ :=
    (TreeModel.joinNode_evalPhys_eq_some agree o n le L R apart pkt away labelDec label_low
      z ys).mp eval
  have out : ys = (((localLine l a xs rs).allPairs).take n).map (fun e => labelDec (z (pkt e))) := by
    rw [localLine,test]
    exact eq
  have len := congrArg List.length out
  rw [List.length_map,List.length_take] at len
  refine Part.join (by omega : 1 ≤ a) ?_ (left xs lh) (right rs rh)
  refine ⟨by omega,by omega,nd,fun _ => by omega,?_,?_⟩
  · intro H s e tip
    have bad := tip.tip
    omega
  · intro H s i j e hit lookup
    have room := hit.room
    rw [e,cap] at room
    rw [out,List.getElem?_map,List.getElem?_take_of_lt room,lookup]
    change some (labelDec (z (pkt (operands H i j)))) = _
    rw [read H s i j e hit]

structure JoinPlace (l : Layer) (a d j m : ℕ) : Prop where
  two : 2 ≤ a
  internal : a < count l / 2
  atDepth : a = 2^d+j
  depth : d < height l
  offset : j < 2^d
  rank : m = height l-1-d

theorem JoinPlace.packet (loc : JoinPlace l a d j m) (mh : m < 10) (jh : j < 1024)
    (loaded : Loaded l I p) (eq : H.active = a) (i k : ℕ) :
    pairQuery l I H i k =
      (Atom.merge ⟨m,mh⟩ ⟨j,jh⟩ (operands H i k).1 (operands H i k).2).query
        (load I) (layerNumber l) p := by
  have idx := loc.atDepth
  have off := loc.offset
  have hi := loc.internal
  exact pair_query loaded H i k d loc.depth (by omega) (by omega)
    (by rw [Nat.pow_succ]; omega) ⟨m,mh⟩ ⟨j,jh⟩ loc.rank (by change j = H.active-2^d; omega)
    (valOf (H.leftRec i)) (valOf (H.rightRec k)) rfl rfl

theorem models_pair {shape : UpperModel.Shape} {dec : Ans → Label} (A B : Kit shape dec)
    (out : UpperModel.Shape) (le : o ≤ n)
    (ok : ∀ {Q : Type} {L R : TreeModel Q Label}, Fits L shape → Fits R shape →
      ∀ (apart : Disjoint L.region R.region) (pkt : Label × Label ↪ Q)
        (away : Disjoint (L.region ∪ R.region) (Set.range pkt)),
      Fits (TreeModel.joinNode agree o n le L R apart pkt away labelDec label_low) out)
    (loc : JoinPlace l a d j m) (mh : m < 10) (jh : j < 1024)
    (pos : 0 < o) (cap : capacity l a = n) (test : agrees (LogHeap.modulus l a) = agree)
    (P : AtPos A.Port m (2*j)) (S : AtPos B.Port m (2*j+1))
    (left : Models l (2*a) A P.run) (right : Models l (2*a+1) B S.run) :
    Models l a (pair A B agree o n le out ok) (combine m j mh jh P S).run := by
  intro Q z e I p h loaded read
  have ltree := left z (lhs (lhs e)) I p h loaded (fun x => read (.inl (.inl x)))
  have rtree := right z (rhs (lhs e)) I p h loaded (fun x => read (.inl (.inr x)))
  let X := A.build (lhs (lhs e))
  let Y := B.build (rhs (lhs e))
  have disj := OwnerModel.separate (lhs e) X.inside Y.inside
  have both := OwnerModel.includeBoth (lhs e) X.inside Y.inside
  have away := OwnerModel.separate e both Set.Subset.rfl
  refine join_part loc.two loc.internal pos le cap test ltree rtree disj (rhs e) away ?_
  intro H s i k eq _
  rw [loc.packet mh jh loaded eq]
  exact read (.inr (operands H i k))
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Uniform2752.Digest (Place)
open UpperModel (Kit Atom Built AtPos combine full single double shortDec short_low firstAt twiceAt)
open OwnerModel (lhs rhs labelDec label_low)
open LowerFrames (leafIndex)
variable {p : Place} {Q : Type} {z : Q → Ans} {site : Fin 1024}
open Uniform2752.JoinTails (widths moduli)
open UpperModel (all_join charged_join charged square fixedStep upgrade nextShape level agreeAt)
variable {c d m : ℕ} {k : Fin 3} {ds : List (ℕ × ℕ)} {dec : Ans → Label}

theorem models_square (A : Kit (full c t) dec) (le : n ≤ c*c)
    (loc : JoinPlace l a d j m) (mh : m < 10) (jh : j < 1024)
    (pos : 0 < n) (cap : capacity l a = n) (md : LogHeap.modulus l a = 1)
    (P : AtPos A.Port m (2*j)) (S : AtPos A.Port m (2*j+1))
    (left : Models l (2*a) A P.run) (right : Models l (2*a+1) A S.run) :
    Models l a (square A n le) (combine m j mh jh P S).run := by
  have test : agrees (LogHeap.modulus l a) = fun _ _ => true := by
    rw [md,agrees_eq 1 (by decide) (by decide)]
    funext x y
    simp [agreeAt]
  exact models_pair A A (full n (t+t+n)) (Nat.le_refl n)
    (agree := fun _ _ => true) (fun l r => all_join l r n le) loc mh jh pos cap test P S left right

theorem models_upgrade (k : Fin 3) (d : ℕ) (A : Kit (full c t) labelDec)
    (b : ℕ) (le : t ≤ b) (name : A.Port ↪ Atom) (ok : Models l a A name) :
    Models l a (upgrade k d A b le) name := ok

theorem models_charged (k : Fin 3) (f : Fin 8)
    (A B : Kit (level k (f.val + 1) ((widths k).get f.succ) c t ds) labelDec)
    (le : (widths k).get f.castSucc ≤ n)
    (chg : (widths k).get f.castSucc ≠ n → (moduli k).get f = 512)
    (loc : JoinPlace l a d j m) (mh : m < 10) (jh : j < 1024)
    (pos : 0 < (widths k).get f.castSucc) (cap : capacity l a = n)
    (md : LogHeap.modulus l a = (moduli k).get f)
    (lo : 0 < (moduli k).get f) (hi : (moduli k).get f ≤ 512)
    (P : AtPos A.Port m (2*j)) (S : AtPos B.Port m (2*j+1))
    (left : Models l (2*a) A P.run) (right : Models l (2*a+1) B S.run) :
    Models l a (charged k f A B n le chg) (combine m j mh jh P S).run := by
  have test : agrees (LogHeap.modulus l a) = agreeAt ((moduli k).get f) := by
    rw [md]; exact agrees_eq _ lo hi
  exact models_pair A B (nextShape k f n c t ds) le (agree := agreeAt ((moduli k).get f))
    (fun l r => charged_join k f l r n le chg) loc mh jh pos cap test P S left right
end
end Alias29.U2752.LogHeap.Logical.Upper
