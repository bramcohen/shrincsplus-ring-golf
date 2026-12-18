import Uniform2754OutsideTripleInteriorLift
import Uniform2754OutsideTripleInteriorFutureProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
open Finset Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}

private def simpleMark (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n) (i x : ℕ) :=
  ∃ y, (firstFrame k r t).marker (Event.tapes k a) (t+1) i x y

private theorem smallIsFull (h : rest t k n a r) (ht : t ≤ 34)
    (l : simpleMark k t r a 0 0 ∨ simpleMark k t r a 1 0) (m : simpleMark k t r a 1 1)
    (u : simpleMark k t r a 0 1 ∨ simpleMark k t r a 1 2) : False := by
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

private theorem markTag {e : Token} {h : Fin n} (ha : present k t r e (a h)) (c : Fin 16)
    (eq : interiorTag e = c) (small : c.val < 5) :
    simpleMark k t r a (if c.val < 2 then 0 else 1) (if c.val < 2 then c.val else c.val-2) := by
  subst c
  have key : e.1 < 5 → At k t r e (a h) := by
    obtain ⟨d,_,rfl,u⟩ := ha
    intro lo
    have l : d.1 < 5 := by simp [group] at lo;omega
    simpa [group,min_eq_right l.le,Nat.sub_eq_zero_of_le l.le] using u
  unfold interiorTag at *
  split_ifs at * <;> try (subst e;exact ⟨h,of_decide_eq_true rfl,of_decide_eq_true rfl,(key (by decide)).2.2⟩)
  all_goals simp at small <;> omega

/-- A sparse probe covering of a residual event has at least four entries. -/
theorem interiorFour {L : History n} (h : rest t k n a r) (ht : t ≤ 34)
    (real : seen k t r L a) (tok : ∀ x ∈ L, x.1 ∈ tokens)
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
      simpleMark k t r a (if c.val < 2 then 0 else 1) (if c.val < 2 then c.val else c.val-2) := by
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
  base : ∀ {S L}, Available S L → mass W (seen k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ short,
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
    mass W (Interior.screened k t r) ≤ T.price 0 0 0 * P.C [] := by
  let U := fun a => if Interior.screened k t r a then W a else 0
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
            · obtain ⟨x,hx,eq⟩ := h
              have u' : seen k t r L x := by
                intro w mw
                obtain ⟨d,mem,rfl',p⟩ := u.1 w mw
                have lo := ((mem_tokens _).mp mem).1
                have z : (Event.path k (x w.2)).site (t+1+d.1) =
                    (Event.path k (a w.2)).site (t+1+d.1) := congrFun (congrFun eq w.2) ⟨d.1,lo⟩
                exact ⟨d,mem,rfl',by unfold At;rw [z];exact p⟩
              have four := interiorFour hx ht u' (facts ok).2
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
      exact ih (m-1) (by omega) _ _ (.add ok hi (original v)) (by rw [card_erase_of_mem hi]; omega)
        (advance paid hit i) hit.2
  apply le_trans _ (aux n 0 0 .start (by simp) (by intro z hz;omega) le_rfl)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    obtain ⟨x,hx,eq⟩ := h
    have d := hx.1
    have rep : repair t k n x r := ⟨d.1.1 _ d.2.1,d.2.2.1⟩
    have pend : wholePending k t r univ [] 0 0 a := by
      refine ⟨by simp [seen],?_⟩
      intro z _ u
      obtain ⟨e,mem,hit,i,q⟩ := wholeCover rep (by omega) hn u
      obtain ⟨m,g⟩ := project mem hit
      have lo := ((mem_tokens _).mp mem).1
      have v : (Event.path k (x i)).site (t+1+e.1) =
          (Event.path k (a i)).site (t+1+e.1) := congrFun (congrFun eq i) ⟨e.1,lo⟩
      exact ⟨group e,m,g,Or.inl rfl,i,mem_univ _,e,mem,rfl,by unfold At;rw [←v];exact q⟩
    rw [if_pos pend]
    exact (if_pos (show Interior.screened k t r a from ⟨x,hx,eq⟩)).symm.le
  exact ite_nonneg (un _) le_rfl

#print axioms interiorBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
