import Uniform2754OutsideTripleDepleteWholeProbe
import Uniform2754OrdinaryHistorySplitThree
import Uniform2754OutsideTripleResidualSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
section
open Finset Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
/-- Eight probes start at 16+128i. Apart from these eight large intervals
each token can hit at most one of the probes. -/
def interiorTag (e : Token) : Fin 16 :=
  if e=(0,0) then 0 else if e=(0,1) then 1 else
  if e=(1,0) then 2 else if e=(1,1) then 3 else if e=(1,2) then 4 else
  if e=(2,1) then 5 else if e=(2,2) then 6 else if e=(2,3) then 7 else
  ⟨8+min 7 ((reach e-17)/128),by omega⟩

def tagHits (t : Fin 16) (b : Fin 8) : Bool :=
  match t.val with
  | 0 => b.val < 4
  | 1 => 4 ≤ b.val
  | 2 => b.val < 2
  | 3 => 2 ≤ b.val && b.val < 6
  | 4 => 6 ≤ b.val
  | 5 => 1 ≤ b.val && b.val < 3
  | 6 => 3 ≤ b.val && b.val < 5
  | 7 => 5 ≤ b.val && b.val < 7
  | _ => b.val + 8 == t.val

theorem interiorTokenCheck : tokens.all (fun e =>
    decide (∀ i : Fin 8, WholeHits (1+8*i.val) e → tagHits (interiorTag e) i = true)) = true :=
  by decide +kernel

def presentTag (a b c : Fin 16) (x : Fin 16) : Prop := a=x ∨ b=x ∨ c=x
instance (a b c x : Fin 16) : Decidable (presentTag a b c x) := by
  unfold presentTag; infer_instance

theorem interiorTagCheck : ∀ a b c : Fin 16,
    (∀ i : Fin 8, tagHits a i = true ∨ tagHits b i = true ∨ tagHits c i = true) →
      (presentTag a b c 0 ∧ presentTag a b c 1) ∨
        (presentTag a b c 0 ∨ presentTag a b c 2) ∧ presentTag a b c 3 ∧
        (presentTag a b c 1 ∨ presentTag a b c 4) :=
  by decide +kernel

#print axioms interiorTagCheck

end

section
open Finset Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}

private def seen (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n) (i x : ℕ) :=
  ∃ y, (firstFrame k r t).marker (Event.tapes k a) (t+1) i x y

private theorem smallIsFull (h : rest t k n a r) (ht : t ≤ 34)
    (l : seen k t r a 0 0 ∨ seen k t r a 1 0) (m : seen k t r a 1 1)
    (u : seen k t r a 0 1 ∨ seen k t r a 1 2) : False := by
  have forbid {xs} (c : Complete (firstFrame k r t) (Event.tapes k a) (t+1) 11 xs)
      (len : xs.length = 3) : False := by
    apply h.2
    refine ⟨⟨h.1,?_⟩,xs,c,len⟩
    rw [min_eq_left (show 11 ≤ 45-t by omega)]
    intro z lo hi
    obtain ⟨w,_,⟨v,p⟩,l',r'⟩ := Band.spans c z lo hi
    exact ⟨_,v,_,_,p,(max_le_iff.mp l' |>.2),(lt_min_iff.mp r').2⟩
  obtain ⟨y,hy⟩ := m
  rcases l with ⟨x,hx⟩|⟨x,hx⟩ <;> rcases u with ⟨z,hz⟩|⟨z,hz⟩
  · exact h.1.2.2.2.1 (FrameOf.bothEdges hx hz)
  · refine forbid (xs:=[⟨0,0,x⟩,⟨1,1,y⟩,⟨1,2,z⟩]) ?_ rfl
    exact .take ⟨⟨of_decide_eq_true rfl,hx⟩,of_decide_eq_true rfl,of_decide_eq_true rfl⟩ (of_decide_eq_true rfl)
      (.take ⟨⟨of_decide_eq_true rfl,hy⟩,of_decide_eq_true rfl,of_decide_eq_true rfl⟩ (of_decide_eq_true rfl)
        (.take ⟨⟨of_decide_eq_true rfl,hz⟩,of_decide_eq_true rfl,of_decide_eq_true rfl⟩ (of_decide_eq_true rfl) .done))
  · refine forbid (xs:=[⟨1,0,x⟩,⟨1,1,y⟩,⟨0,1,z⟩]) ?_ rfl
    exact .take ⟨⟨of_decide_eq_true rfl,hx⟩,of_decide_eq_true rfl,of_decide_eq_true rfl⟩ (of_decide_eq_true rfl)
      (.take ⟨⟨of_decide_eq_true rfl,hy⟩,of_decide_eq_true rfl,of_decide_eq_true rfl⟩ (of_decide_eq_true rfl)
        (.take ⟨⟨of_decide_eq_true rfl,hz⟩,of_decide_eq_true rfl,of_decide_eq_true rfl⟩ (of_decide_eq_true rfl) .done))
  · refine forbid (xs:=[⟨1,0,x⟩,⟨1,1,y⟩,⟨1,2,z⟩]) ?_ rfl
    exact .take ⟨⟨of_decide_eq_true rfl,hx⟩,of_decide_eq_true rfl,of_decide_eq_true rfl⟩ (of_decide_eq_true rfl)
      (.take ⟨⟨of_decide_eq_true rfl,hy⟩,of_decide_eq_true rfl,of_decide_eq_true rfl⟩ (of_decide_eq_true rfl)
        (.take ⟨⟨of_decide_eq_true rfl,hz⟩,of_decide_eq_true rfl,of_decide_eq_true rfl⟩ (of_decide_eq_true rfl) .done))

private theorem few {α : Type} {L : List α} (hn : L ≠ []) (hl : L.length ≤ 3) :
    ∃ x ∈ L, ∃ y ∈ L, ∃ z ∈ L, ∀ w ∈ L, w=x ∨ w=y ∨ w=z := by
  rcases L with _|⟨x,_|⟨y,_|⟨z,_|⟨w,v⟩⟩⟩⟩
  · contradiction
  · exact ⟨x,by simp,x,by simp,x,by simp,by simp⟩
  · exact ⟨x,by simp,y,by simp,y,by simp,by simp⟩
  · exact ⟨x,by simp,y,by simp,z,by simp,by simp⟩
  · simp at hl; omega

private theorem markTag {e : Token} {h : Fin n} (ha : At k t r e (a h)) (c : Fin 16)
    (eq : interiorTag e = c) (small : c.val < 5) :
    seen k t r a (if c.val < 2 then 0 else 1) (if c.val < 2 then c.val else c.val-2) := by
  subst c
  have key := ha.2.2
  unfold interiorTag at *
  split_ifs at * <;> try (subst e;exact ⟨h,of_decide_eq_true rfl,of_decide_eq_true rfl,key⟩)
  all_goals simp at small <;> omega

/-- A sparse probe covering of a residual event has at least four entries. -/
theorem interiorFour {L : History n} (h : rest t k n a r) (ht : t ≤ 34)
    (real : realizes k t r L a) (tok : ∀ x ∈ L, x.1 ∈ tokens)
    (paid : ∀ i : Fin 8, ∃ x ∈ L, WholeHits (1+8*i.val) x.1) : 4 ≤ L.length := by
  by_contra short
  have ne : L ≠ [] := by
    obtain ⟨w,m,_⟩ := paid 0
    rintro rfl
    contradiction
  obtain ⟨x,mx,y,my,z,mz,all⟩ := few ne (by omega)
  have transfer (c : Fin 16)
      (u : presentTag (interiorTag x.1) (interiorTag y.1) (interiorTag z.1) c)
      (v : c.val < 5) :
      seen k t r a (if c.val < 2 then 0 else 1) (if c.val < 2 then c.val else c.val-2) := by
    rcases u with u|u|u
    · exact markTag (real _ mx) c u v
    · exact markTag (real _ my) c u v
    · exact markTag (real _ mz) c u v
  have cover (i : Fin 8) :
      tagHits (interiorTag x.1) i = true ∨ tagHits (interiorTag y.1) i = true ∨
      tagHits (interiorTag z.1) i = true := by
    obtain ⟨w,m,u⟩ := paid i
    have q := of_decide_eq_true (List.all_eq_true.mp interiorTokenCheck _ (tok _ m)) i u
    rcases all w m with rfl|rfl|rfl
    · exact Or.inl q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr q)
  rcases interiorTagCheck _ _ _ cover with ⟨l,u⟩|⟨l,m,u⟩
  · obtain ⟨_,p⟩ := transfer 0 l (by decide)
    obtain ⟨_,q⟩ := transfer 1 u (by decide)
    exact h.1.2.2.2.1 (FrameOf.bothEdges p q)
  refine smallIsFull h ht ?_ (transfer 3 m (by decide)) ?_
  · exact l.imp (fun g => transfer 0 g (by decide)) (fun g => transfer 2 g (by decide))
  · exact u.imp (fun g => transfer 1 g (by decide)) (fun g => transfer 4 g (by decide))

#print axioms interiorFour
end

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
section
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}
variable {W : Bucket n → ℚ}

private theorem facts {S : Finset (Fin n)} {L : History n} (ok : Available S L) :
    S.card+L.length = n ∧ ∀ x ∈ L, x.1 ∈ tokens := by
  induction ok with
  | start => simp
  | @add S L i e h m u ih =>
    refine ⟨?_,?_⟩
    · rw [card_erase_of_mem m,List.length_cons]
      have := card_pos.mpr (show S.Nonempty from ⟨i,m⟩)
      omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact u
    exact ih.2 x mem

def PrefixPaid (L : History n) (b : ℕ) :=
  ∀ z, z < b → ∃ x ∈ L, WholeHits z x.1

private theorem advance {b : ℕ} {L : History n} {e : Token} (hp : PrefixPaid L b)
    (hit : WholeHits b e) (i : Fin n) : PrefixPaid ((e,i)::L) (wholeJump e) := by
  intro z hz
  by_cases past : z < b
  · obtain ⟨x,m,h⟩ := hp z past
    exact ⟨x,List.mem_cons_of_mem _ m,h⟩
  have l := hit.1
  have u : wholeStart b ≤ wholeStart z := by unfold wholeStart; omega
  exact ⟨(e,i),List.mem_cons_self,show WholeHits z e from ⟨by omega,hz⟩⟩

/-- Rates may depend on the number of already requested tickets and on
the next location. Eligibility can be incorporated by using zero rates. -/
structure InteriorBudget (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ)
    (rate : ℕ → Token → ℚ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens,
    (∑ i ∈ S,C ((e,i)::L)) ≤ rate L.length e * C L

/-- A finite dynamic program certificate. No terminal payment is needed
for the length-two or length-three paths. -/
structure InteriorTable (n : ℕ) (rate : ℕ → Token → ℚ) where
  price : ℕ → ℕ → ℕ → ℚ
  nn : ∀ d b p, 0 ≤ price d b p
  close : ∀ d b p, d ≤ n → 4 ≤ d → 62 ≤ b → 1 ≤ price d b p
  step : ∀ d b p, d < n → b < 62 → p ≤ b →
    (∑ e ∈ wholeCandidates b p,price (d+1) (wholeJump e) (b+1) * rate d e) ≤ price d b p

theorem interiorBill {rate : ℕ → Token → ℚ} (P : InteriorBudget k t r W rate)
    (T : InteriorTable n rate) (ht : t ≤ 34) (hn : n ≤ 28) (nn : ∀ a, 0 ≤ W a) :
    mass W (fun a => rest t k n a r) ≤ T.price 0 0 0 * P.C [] := by
  let U := fun a => if rest t k n a r then W a else 0
  have un : ∀ a, 0 ≤ U a := fun a => ite_nonneg (nn a) le_rfl
  have aux (m b p : ℕ) {S : Finset (Fin n)} {L : History n} (ok : Available S L)
      (lb : S.card ≤ m) (paid : PrefixPaid L b) (hp : p ≤ b) :
      mass U (wholePending k t r S L b p) ≤ T.price L.length b p * P.C L := by
    induction m using Nat.strong_induction_on generalizing b p S L with
    | h m ih =>
      have size := (facts ok).1
      have pos : 0 ≤ P.C L := le_trans (sum_nonneg
        (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
      by_cases stop : 62 ≤ b ∧ 4 ≤ L.length
      · apply le_trans _ ((P.base ok).trans (le_mul_of_one_le_left pos
          (T.close _ _ _ (by omega) stop.2 stop.1)))
        unfold mass
        apply sum_le_sum
        intro a _
        split
        · rename_i u
          rw [if_pos u.1]
          dsimp [U]
          split
          · exact le_rfl
          exact nn a
        exact ite_nonneg (nn a) le_rfl
      by_cases done : 62 ≤ b ∨ S.card=0
      · apply le_trans _ (mul_nonneg (T.nn _ _ _) pos)
        apply sum_nonpos
        intro a _
        split
        · rename_i u
          dsimp [U]
          split
          · rename_i h
            by_cases endp : 62 ≤ b
            · have four := interiorFour h ht u.1 (facts ok).2
                (fun i => paid (1+8*i.val) (by omega))
              omega
            obtain ⟨_,_,_,_,i,hi,_⟩ := u.2 b le_rfl (by omega)
            have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
            omega
          exact le_rfl
        exact le_rfl
      apply le_trans (wholeExpand un S L b p (by omega))
      apply le_trans _ (mul_le_mul_of_nonneg_right (T.step _ _ _ (by omega) (by omega) hp) pos)
      rw [sum_mul]
      apply sum_le_sum
      intro e he
      obtain ⟨v,hit,_⟩ := wholeMem.mp he
      rw [mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left (P.row ok e v) (T.nn _ _ _))
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      exact ih (m-1) (by omega) _ _ (.add ok hi v) (by rw [card_erase_of_mem hi]; omega)
        (advance paid hit i) hit.2
  apply le_trans _ (aux n 0 0 .start (by simp) (by intro z hz;omega) le_rfl)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have d := h.1
    have rep : repair t k n a r := ⟨d.1.1 _ d.2.1,d.2.2.1⟩
    have pend : wholePending k t r univ [] 0 0 a := by
      refine ⟨by simp [realizes],?_⟩
      intro z _ u
      obtain ⟨e,mem,hit,i,q⟩ := wholeCover rep (by omega) hn u
      exact ⟨e,mem,hit,Or.inl rfl,i,mem_univ _,q⟩
    rw [if_pos pend]
    exact (if_pos h).symm.le
  exact ite_nonneg (un _) le_rfl

#print axioms interiorBill
end

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}

/-- Disintegrate the actual occurrence cost by target ticket. -/
def interiorMean (k : Fin 3) (n : ℕ) (G : Ticket → ℚ) :=
  Load.unitCap k * avg G / (Fintype.card (Bucket n):ℚ)

theorem interiorSwap (t : ℕ) (k : Fin 3) (n : ℕ) :
    occurrenceCost (rest t) k n = interiorMean k n
      (fun r => mass (fun _ => 1) (fun a => rest t k n a r)) := by
  simp only [occurrenceCost,interiorMean,avg,mass,Masks.ind,←mul_sum,←sum_div]
  rw [sum_comm]

private theorem interiorPush {G : Ticket → ℚ} {w : ℚ}
    (h : ∀ r, mass (fun _ => 1) (fun a => rest t k n a r) ≤ w * G r) :
    occurrenceCost (rest t) k n ≤ w * interiorMean k n G := by
  rw [interiorSwap,interiorMean,interiorMean]
  rw [← mul_div_assoc,mul_left_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  unfold avg
  rw [←mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

/-- No charge at loads 1, 2 or 3, without any conditional rate assumption. -/
theorem interiorTiny (ht : t ≤ 34) (hn : n < 4) (k : Fin 3) :
    occurrenceCost (rest t) k n ≤ 0 := by
  suffices occurrenceCost (rest t) k n ≤ 0 * interiorMean k n (fun _ => 1) by simpa
  apply interiorPush
  intro r
  let P : InteriorBudget k t r (fun _ : Bucket n => 1) (fun _ _ => (n:ℚ)) :=
    { C := fun _ => ∑ _ : Bucket n, (1:ℚ)
      base := by
        intro S L ok
        apply sum_le_sum
        intro a _
        split <;> norm_num
      row := by
        intro S L ok e he
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => zero_le_one))
        exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S) }
  let T : InteriorTable n (fun _ _ => (n:ℚ)) :=
    { price := fun _ _ _ => 0
      nn := by simp
      close := by intros;omega
      step := by simp }
  exact (interiorBill P T ht (by omega) (fun _ => zero_le_one)).trans (by simp [T])

/-- The same root payment that prices three normalized assignments can
price a sparse extension when the individual requests obey these rates.
No comparison to the physical ordered occurrence itself is assumed. -/
structure InteriorCell (t : ℕ) (k : Fin 3) (n : ℕ) (G : Ticket → ℚ) (w : ℚ) where
  W : Ticket → Bucket n → ℚ
  nn : ∀ r a, 0 ≤ W r a
  paid : ∀ r a, rest t k n a r → 1 ≤ W r a
  rate : Ticket → ℕ → Token → ℚ
  P : ∀ r, InteriorBudget k t r (W r) (rate r)
  T : ∀ r, InteriorTable n (rate r)
  quote : ∀ r, (T r).price 0 0 0 * (P r).C [] ≤ w * G r

theorem interiorCell {G : Ticket → ℚ} {w : ℚ} (H : InteriorCell t k n G w)
    (ht : t ≤ 34) (hn : n ≤ 28) :
    occurrenceCost (rest t) k n ≤ w * interiorMean k n G := by
  apply interiorPush
  intro r
  apply le_trans _ ((interiorBill (H.P r) (H.T r) ht hn (H.nn r)).trans (H.quote r))
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · exact H.paid _ _ ‹_›
  exact le_rfl

#print axioms interiorTiny
#print axioms interiorCell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
