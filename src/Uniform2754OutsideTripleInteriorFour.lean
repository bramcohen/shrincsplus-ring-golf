import Uniform2754OutsideTripleDepleteWholeProbe
import Uniform2754OrdinaryHistorySplitThree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
section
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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
