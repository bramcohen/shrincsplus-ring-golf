import Uniform2754ChainFootprintSweep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Lanes
open Sparse.Roll Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

/-! Each input contributes to a distinct digit and to one extra digit
    containing their sum. The top digit bounds all the individual ones. -/
def coded (R m : ℕ) (f : ℕ → ℕ) := ∑ j ∈ range m, (R^j + R^m)*f j

def guardDigit (m : ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  if j=m then ∑ t ∈ range m, f t else f j

theorem coded_eq (R m : ℕ) (f : ℕ → ℕ) :
    coded R m f = _root_.Alias29.Radix.encode R (m+1) (guardDigit m f) := by
  rw [coded,_root_.Alias29.Radix.encode,sum_range_succ]
  simp only [add_mul,sum_add_distrib,← mul_sum,guardDigit,if_true]
  congr 1
  · refine sum_congr rfl ?_
    intro j hj
    rw [if_neg (Nat.ne_of_lt (mem_range.mp hj)),Nat.mul_comm]
  · rw [Nat.mul_comm]

theorem coded_read (R m : ℕ) (f : ℕ → ℕ) (j : ℕ) (hj : j < m)
    (lt : coded R m f < R^(m+1)) :
    (coded R m f / R^j) % R = f j := by
  have bound : (∑ t ∈ range m, f t) < R := by
    by_contra! h
    apply (not_le.mpr lt)
    rw [pow_succ,coded]
    refine le_trans (Nat.mul_le_mul_left _ h) ?_
    rw [mul_sum]
    exact sum_le_sum fun t _ => Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have pos : 0 < R := (Nat.zero_le _).trans_lt bound
  have small : ∀ k < m+1, guardDigit m f k < R := by
    intro k hk
    rw [guardDigit]
    split
    · exact bound
    · exact lt_of_le_of_lt (single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega))) bound
  rw [coded_eq,← unpackAt,_root_.Alias29.Radix.extract R pos (m+1) _ small j (by omega),
    guardDigit,if_neg (Nat.ne_of_lt hj)]

/-- A successful packed cell represents all the indicated cells. -/
def Linked (R m : ℕ) (x : Cell) (X : ℕ → Cell) :=
  ∀ z, x = some z → ∃ f : ℕ → ℕ, z = coded R m f ∧ ∀ j < m, X j = some (f j)

section
variable {R m : ℕ} {x y : Cell} {X Y : ℕ → Cell}

theorem linked_zero (R m : ℕ) : Linked R m (some 0) (fun _ => some 0) := by
  rintro z h
  cases h
  exact ⟨fun _ => 0, by simp [coded], fun _ _ => rfl⟩

theorem Linked.add_pair (hx : Linked R m x X) (hy : Linked R m y Y) :
    Linked R m (add x y) (fun j => add (X j) (Y j)) := by
  intro z h
  cases x with
  | none => contradiction
  | some x =>
    cases y with
    | none => contradiction
    | some y =>
      obtain ⟨f,hf,xf⟩ := hx _ rfl
      obtain ⟨g,hg,yg⟩ := hy _ rfl
      have e : x+y = z := Option.some.inj h
      refine ⟨fun t => f t + g t, ?_, ?_⟩
      · rw [← e,hf,hg]
        simp only [coded,mul_add,sum_add_distrib]
      · intro j hj
        dsimp only
        rw [xf j hj,yg j hj]
        rfl

theorem Linked.scale (hx : Linked R m x X) (a : ℕ) :
    Linked R m (times a x) (fun j => times a (X j)) := by
  by_cases ha : a=0
  · subst a
    exact linked_zero R m
  intro z h
  rw [times,if_neg ha] at h
  cases x with
  | none => contradiction
  | some x =>
    obtain ⟨f,hf,xf⟩ := hx _ rfl
    have e : a*x=z := Option.some.inj h
    refine ⟨fun t => a*f t, ?_, ?_⟩
    · rw [← e,hf,coded,coded,mul_sum]
      exact sum_congr rfl fun _ _ => Nat.mul_left_comm _ _ _
    · intro j hj
      dsimp only
      rw [xf j hj,times,if_neg ha]
      rfl

theorem linked_series {f : ℕ → Cell} {F : ℕ → ℕ → Cell} (d : ℕ)
    (h : ∀ j < d, Linked R m (f j) (F j)) :
    Linked R m (series f d) (fun t => series (fun j => F j t) d) := by
  induction d with
  | zero => exact linked_zero R m
  | succ d ih =>
    simp only [series]
    exact (ih (fun j hj => h j (by omega))).add_pair (h d (by omega))

theorem Linked.read (h : Linked (2^R) m x X) {v j : ℕ} (hv : x=some v)
    (hj : j < m) (lim : v < (1 <<< (R*(m+1)))) :
    X j = some (Index.digit R v j) := by
  obtain ⟨f,rfl,hf⟩ := h v hv
  rw [hf j hj, Index.digit,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,Nat.mul_comm j R,pow_mul]
  rw [Nat.shiftLeft_eq,one_mul,pow_mul] at lim
  rw [coded_read _ _ _ _ hj lim]

end

theorem sum_success (a : ℕ → ℕ) (ha : ∀ j, 0 < a j) (X : ℕ → Cell) (m z : ℕ)
    (ok : series (fun j => times (a j) (X j)) m = some z) :
    z = (∑ j ∈ range m, a j * (X j).getD 0) ∧
      ∀ j < m, X j = some ((X j).getD 0) := by
  induction m generalizing z with
  | zero =>
    cases ok
    exact ⟨by simp, by simp⟩
  | succ m ih =>
    rw [series,times,if_neg (Nat.ne_of_gt (ha m))] at ok
    cases prev : series (fun j => times (a j) (X j)) m with
    | none =>
      rw [prev] at ok
      contradiction
    | some p =>
      rw [prev] at ok
      obtain ⟨ep,hp⟩ := ih p prev
      cases last : X m with
      | none =>
        rw [last] at ok
        contradiction
      | some v =>
        rw [last] at ok
        have e : p + a m * v = z := Option.some.inj ok
        constructor
        · rw [← e,ep,sum_range_succ,last]
          rfl
        · intro j hj
          by_cases h : j=m
          · subst j
            rw [last]
            rfl
          · exact hp _ (by omega)

def stack (w m : ℕ) (X : ℕ → Cell) :=
  series (fun j => times ((1 <<< (w*j)) + (1 <<< (w*m))) (X j)) m

theorem stack_ok (w m : ℕ) (X : ℕ → Cell) :
    Linked (2^w) m (stack w m X) X := by
  intro z hz
  simp only [stack,Nat.shiftLeft_eq,one_mul,pow_mul] at hz
  have pos : ∀ j : ℕ, 0 < (2^w)^j + (2^w)^m :=
    fun _ => Nat.add_pos_left (Nat.pow_pos (Nat.pow_pos (by decide))) _
  have h := sum_success _ pos X m z hz
  exact ⟨fun j => (X j).getD 0,h⟩

abbrev Ops := List (ℕ × Bool × ℕ)

def push (v : ℕ) (o : Bool) (s : ℕ) (xs : Ops) :=
  if v = 0 then xs else (v,o,s)::xs

def pairs (G : Bool → ℕ → ℕ) : ℕ → Ops
  | 0 => []
  | s+1 => push (G true s) true s (push (G false s) false s (pairs G s))

def dot (S : Bool → ℕ → Cell) : Ops → Cell
  | [] => some 0
  | (v,o,s)::xs => Sparse.Roll.fuse (dot S xs) v (S o s)

def slice (A : Deck) (N k d : ℕ) (i : Bool) (S : Bool → ℕ → Cell) :=
  dot S (pairs (Blend.combine A N k d i) (k+d+1))

theorem push_ok (S : Bool → ℕ → Cell) (v : ℕ) (o : Bool) (s : ℕ) (xs : Ops) :
    dot S (push v o s xs) = add (dot S xs) (times v (S o s)) := by
  by_cases hv : v=0
  · rw [push,if_pos hv,hv]
    exact (Sparse.Roll.add_zero _).symm
  · rw [push,if_neg hv,dot,Sparse.Roll.fuse_eq _ _ _ hv]

theorem pairs_ok (G : Bool → ℕ → ℕ) (S : Bool → ℕ → Cell) (m : ℕ) :
    dot S (pairs G m) = series (fun j =>
      times (G (decide (j%2=1)) (j/2)) (S (decide (j%2=1)) (j/2))) (m*2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pairs,push_ok,push_ok,ih,Nat.succ_mul]
    simp only [series,Nat.mul_mod_left,Nat.mul_add_mod_self_right,
      Nat.mul_div_cancel _ (by decide : 0 < 2),show (m*2+1)/2=m by omega]
    rfl

theorem slice_eq : slice = Blend.slice := by
  funext A N k d i S
  rw [slice,pairs_ok,Blend.slice,Blend.entries,Blend.applyTo_eq]

def width (n : ℕ) := 72*n+128

/-! For a fixed output flag and count s, stack prices at every possible
    total t. One dot product then serves the whole range of r. -/
def pack (n : ℕ) (P : PartialPage) (o : Bool) (s : ℕ) :=
  Sparse.Roll.flag o fun o => Sparse.Roll.put s fun s =>
    stack (width n) (n+1) (fun j => P.other o s (j-s))

def basic (n r m : ℕ) (P : PartialPage) (o : Bool) (s : ℕ) :=
  P.other o s (min (n-s) (r+(m-s)))

theorem linked_slice {R m : ℕ} (A : Deck) (N k d : ℕ) (i : Bool)
    (B : Bool → ℕ → Cell) (F : ℕ → Bool → ℕ → Cell)
    (h : ∀ o s, Linked R m (B o s) (fun t => F t o s)) :
    Linked R m (slice A N k d i B) (fun t => slice A N k d i (F t)) := by
  simp only [slice,pairs_ok]
  apply linked_series
  intro j _
  exact (h (decide (j%2=1)) (j/2)).scale _

theorem linked_pack (A : Deck) (N n k d : ℕ) (i : Bool) (P : PartialPage) :
    Linked (2^width n) (n+1) (slice A N k d i (pack n P))
      (fun t => slice A N k d i (fun o s => P.other o s (t-s))) := by
  apply linked_slice
  intro o s
  rw [pack,Sparse.Roll.flag_eq,Sparse.Roll.put_eq]
  exact stack_ok _ _ _

theorem align (A : Deck) (N n k d : ℕ) (i : Bool) (P : PartialPage) (r : ℕ) :
    slice A N k d i (fun o s => P.other o s (min n (r+(k+d))-s)) =
      slice A N k d i (basic n r (k+d) P) := by
  simp only [slice,pairs_ok,basic]
  apply Blend.series_congr
  intro j hj
  rw [show min n (r+(k+d)) - j/2 = min (n-j/2) (r+(k+d-j/2)) by omega]

/-- The ordinary dot product is the fallback for a missing strip or
    a packed sum which could have carried into another digit. -/
def diagonal (A : Deck) (N n k d : ℕ) (i : Bool) (P : PartialPage) (r : ℕ) :=
  let fallback := fun _ : Unit => slice A N k d i (basic n r (k+d) P)
  match slice A N k d i (pack n P) with
  | none => fallback ()
  | some z =>
    if z < (1 <<< (width n*(n+2))) then
      some (Index.digit (width n) z (min n (r+(k+d))))
    else fallback ()

theorem diagonal_eq (A : Deck) (N n k d : ℕ) (i : Bool) (P : PartialPage) (r : ℕ) :
    diagonal A N n k d i P r = Blend.slice A N k d i (basic n r (k+d) P) := by
  rw [← slice_eq,← align,diagonal]
  dsimp only
  split
  · exact (align _ _ _ _ _ _ _ _).symm
  · rename_i z hz
    split
    · rename_i lt
      exact ((linked_pack A N n k d i P).read hz (by omega) lt).symm
    · exact (align _ _ _ _ _ _ _ _).symm

def pool (u b n N : ℕ) (A : Deck) (P : PartialPage) (k r : ℕ) (i : Bool) (cut : ℕ) :=
  Sparse.Roll.put k fun k => Sparse.Roll.put r fun r => Sparse.Roll.put cut fun cut =>
  let L := Packed.pool u b n k r
  let start := min (n+1) cut
  Sparse.Roll.evalTerms (fun j => Blend.weight u b n k L (start+j))
    (fun j => Sparse.Roll.put (start+j) fun d => Sparse.Roll.flag i fun i =>
      diagonal A N n k d i P r)
    (n-k+1-start)

theorem pool_eq : pool = Blend.pool := by
  funext u b n N A P k r i cut
  simp only [pool,Blend.pool,Sparse.Roll.put_eq,Sparse.Roll.flag_eq,diagonal_eq]
  rfl

def shared (u b n N : ℕ) (A : Deck) (C : Switches) (P : PartialPage) : PartialPage where
  kept i w := if w.k+w.x+w.y+w.z ≤ n then
    raiseValue (Packed.scale u b n 1)
      (add (Sparse.Roll.fine u b n N A P w i (C b i w)) (pool u b n N A P w.k (w.x+w.y+w.z) i (C b i w)))
    else none
  other i k r := if k+r ≤ n then
    raiseValue (Packed.scale u b n 1) (pool u b n N A P k r i 0) else none

theorem shared_eq : shared = Higher.advance := by
  rw [← Blend.shared_eq]
  funext u b n N A C P
  rw [shared,Blend.shared,pool_eq]

def stage (u n N v b : ℕ) (A : Deck) (C : Switches) (P : PartialPage) :=
  Sparse.Roll.remember (pad (shared u b n N A C (raisePage P)) v)

def seven (u n N : ℕ) (A : ℕ → Deck) (C : Switches) (v : ℕ) (P : PartialPage) :=
  let p₇ := Sparse.Roll.remember P
  let p₆ := stage u n N v 6 (A 4) C p₇
  let p₅ := stage u n N v 5 (A 4) C p₆
  let p₄ := stage u n N v 4 (A 4) C p₅
  let p₃ := stage u n N v 3 (A 4) C p₄
  let p₂ := stage u n N v 2 (A 4) C p₃
  let p₁ := stage u n N v 1 (A 1) C p₂
  stage u n N v 0 (A 0) C p₁

theorem stage_eq : stage = Blend.stage := by
  funext u n N v b A C P
  rw [stage,Blend.stage,shared_eq,Blend.shared_eq]

theorem seven_eq (u n N : ℕ) (A : ℕ → Deck) (C : Switches) (v : ℕ) (P : PartialPage)
    (h₂ : A 2 = A 4) (h₃ : A 3 = A 4) (h₅ : A 5 = A 4) (h₆ : A 6 = A 4) :
    seven u n N A C v P = Sparse.Roll.run u n N A C 7 v P 7 := by
  rw [← Blend.seven_eq u n N A C v P h₂ h₃ h₅ h₆]
  simp only [seven,Blend.seven,stage_eq]

#print axioms seven_eq

/-! The same linearity applies to independent suffix dates. Here the
    digit is a date. Extract the unrounded result before division. -/
def packedPool (u b n N : ℕ) (A : Deck) (P : PartialPage) (k r : ℕ) (i : Bool) (cut : ℕ) :=
  Sparse.Roll.put k fun k => Sparse.Roll.put r fun r => Sparse.Roll.put cut fun cut =>
  let L := Packed.pool u b n k r
  let start := min (n+1) cut
  Sparse.Roll.evalTerms (fun j => Blend.weight u b n k L (start+j))
    (fun j => Sparse.Roll.put (start+j) fun d => Sparse.Roll.flag i fun i =>
      Sparse.Roll.put (k+d) fun m => slice A N k d i (basic n r m P))
    (n-k+1-start)

def bundle (w m : ℕ) (F : ℕ → PartialPage) : PartialPage where
  kept _ _ := none
  other o s r := Sparse.Roll.flag o fun o => Sparse.Roll.put s fun s => Sparse.Roll.put r fun r =>
    stack w m (fun t => (F t).other o s r)

def takeDigit (w m j : ℕ) (c : Cell) : Cell :=
  match c with
  | none => none
  | some z =>
    if z < (1 <<< (w*(m+1))) then some (Index.digit w z j) else none

def pieces (u n N b : ℕ) (A : Deck) (w m : ℕ) (F : ℕ → PartialPage) (j : ℕ) : PartialPage where
  kept _ _ := none
  other i k r := if k+r ≤ n then
    Sparse.Roll.put k fun k => Sparse.Roll.put r fun r => Sparse.Roll.flag i fun i =>
    raiseValue (Packed.scale u b n 1)
      (takeDigit w m j (packedPool u b n N A (bundle w m F) k r i 0))
    else none

def valid (u n N b : ℕ) (A : Deck) (w m : ℕ)
    (T : ℕ → Index.Block) (F : ℕ → PartialPage) :=
  (List.range m).all fun j => decide (Index.Accepted (T j) (pieces u n N b A w m F j))

def date (p j : ℕ) : Fin 44 := ⟨(p+j)%44, Nat.mod_lt _ (by decide)⟩

def groupCheck (u n N : ℕ) (D : Deck) (W : Fin 44 → Index.Cache) (H : Fin 44 → PartialPage) :=
  valid u n N 9 D (width n) 4 (fun j => W (date 40 j) 9) (fun j => H (date 40 j)) &&
  valid u n N 8 D (width n) 8 (fun j => W (date 36 j) 8)
    (fun j => if j < 4 then H (date 36 j) else Index.loadStep (W (date 36 j)) 9)

theorem bundle_pool (u n N b : ℕ) (A : Deck) (w m : ℕ) (F : ℕ → PartialPage)
    (k r : ℕ) (i : Bool) :
    Linked (2^w) m (packedPool u b n N A (bundle w m F) k r i 0)
      (fun t => Blend.pool u b n N A (raisePage (F t)) k r i 0) := by
  simp only [packedPool,Blend.pool,Sparse.Roll.put_eq,Sparse.Roll.flag_eq,Sparse.Roll.terms_eq,← slice_eq]
  apply linked_series
  intro a _
  apply Linked.scale
  apply linked_slice
  intro o s
  simp only [basic,bundle,Sparse.Roll.put_eq,Sparse.Roll.flag_eq,raisePage]
  exact stack_ok _ _ _

theorem take_ok {w m j : ℕ} {c : Cell} {X : ℕ → Cell}
    (h : Linked (2^w) m c X) (hj : j < m) (z : ℕ)
    (ok : takeDigit w m j c = some z) : X j = some z := by
  cases c with
  | none => contradiction
  | some v =>
    by_cases lim : v < 1 <<< (w*(m+1))
    · rw [h.read rfl hj lim]
      rwa [takeDigit,if_pos lim] at ok
    · rw [takeDigit,if_neg lim] at ok
      contradiction

theorem piece_ok (u n N b : ℕ) (A : ℕ → Deck) (C : Switches) (w m : ℕ) (F : ℕ → PartialPage)
    (j : ℕ) (hj : j < m) (i : Bool) (k r z : ℕ)
    (ok : (pieces u n N b (A b) w m F j).other i k r = some z) :
    (pad (Higher.advance u b n N (A b) C (raisePage (F j))) 0).other i k r = some z := by
  simp only [pieces,Sparse.Roll.put_eq,Sparse.Roll.flag_eq] at ok
  rw [← Blend.shared_eq]
  simp only [pad,Blend.shared,Sparse.Roll.add_zero]
  split
  · rename_i hk
    rw [if_pos hk] at ok
    generalize ht : takeDigit w m j (packedPool u b n N (A b) (bundle w m F) k r i 0) = c at ok
    cases c with
    | none => contradiction
    | some v =>
      rw [take_ok (bundle_pool u n N b (A b) w m F k r i) hj v ht]
      exact ok
  · rename_i hk
    rw [if_neg hk] at ok
    contradiction

theorem valid_ok (u n N b : ℕ) (A : ℕ → Deck) (C : Switches) (w m : ℕ)
    (T : ℕ → Index.Cache) (F : ℕ → PartialPage)
    (h : valid u n N b (A b) w m (fun j => T j b) F = true) (j : ℕ) (hj : j < m) :
    Index.ticket u n N A C (T j) (F j) 0 b = true := by
  rw [valid,List.all_eq_true] at h
  have good := of_decide_eq_true (h j (List.mem_range.mpr hj))
  rw [Index.ticket,decide_eq_true_eq]
  constructor
  · intro t ht
    have bad := good.1 t ht
    contradiction
  · intro t ht
    exact piece_ok u n N b A C w m F j hj _ _ _ _ (good.2 t ht)

theorem group_ok (u n N : ℕ) (A : ℕ → Deck) (C : Switches)
    (W : Fin 44 → Index.Cache) (H : Fin 44 → PartialPage) (same : A 9 = A 8)
    (ok : groupCheck u n N (A 8) W H = true) :
    Index.Sweep.suffixes u n N A C W H = true := by
  rw [groupCheck,Bool.and_eq_true] at ok
  have a := valid_ok u n N 9 A C (width n) 4 (fun j => W (date 40 j))
    (fun j => H (date 40 j)) (by rw [same]; exact ok.1)
  have b := valid_ok u n N 8 A C (width n) 8 (fun j => W (date 36 j))
    (fun j => if j<4 then H (date 36 j) else Index.loadStep (W (date 36 j)) 9) ok.2
  have one (j : ℕ) (hj : j < 4) :
      Index.Sweep.one u n N (A 8) C (W (date 36 j)) (H (date 36 j)) = true := by
    rw [Index.Sweep.one,Index.Sweep.check_eq]
    have hit := b j (by omega)
    rw [if_pos hj] at hit
    exact hit
  have two (j : ℕ) (hj : j < 4) :
      Index.Sweep.two u n N (A 8) C (W (date 40 j)) (H (date 40 j)) = true := by
    have hit := a j hj
    have next := b (j+4) (by omega)
    have shift : date 36 (j+4) = date 40 j := by
      apply Fin.ext
      simp only [date]
      rw [show 36+(j+4) = 40+j by omega]
    rw [← Index.Sweep.check_eq,same] at hit
    rw [if_neg (show ¬ j+4<4 by omega),shift,← Index.Sweep.check_eq] at next
    rw [Index.Sweep.two,Bool.and_eq_true]
    exact ⟨hit,next⟩
  rw [Index.Sweep.suffixes,Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  constructor
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact one 0 (by decide)
    · exact one 1 (by decide)
    · exact one 2 (by decide)
    · exact one 3 (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact two 0 (by decide)
    · exact two 1 (by decide)
    · exact two 2 (by decide)
    · exact two 3 (by decide)

#print axioms group_ok

def ticket (u n N : ℕ) (A : ℕ → Deck) (C : Switches) (F : Index.Cache)
    (P : PartialPage) (v j : ℕ) :=
  decide (Index.Accepted (F j)
    (pad (shared u j n N (A j) C (raisePage (Sparse.Roll.remember P))) v))

theorem ticket_eq : ticket = Index.ticket := by
  funext u n N A C F P v j
  rw [ticket,Index.ticket,shared_eq,Sparse.Roll.remember_eq]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Lanes
