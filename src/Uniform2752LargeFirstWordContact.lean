import Uniform2752LargeFirstPayments

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false

section
variable {S U : Type} [Fintype U]

def sandwich (x y : ℚ) := 0 ≤ x ∧ x ≤ y

theorem sandwich.add {a b c d : ℚ} (h : sandwich a b) (g : sandwich c d) :
    sandwich (a+c) (b+d) := ⟨add_nonneg h.1 g.1,add_le_add h.2 g.2⟩

theorem sandwich.mul {a b c d : ℚ} (h : sandwich a b) (g : sandwich c d) :
    sandwich (a*c) (b*d) :=
  ⟨mul_nonneg h.1 g.1,mul_le_mul h.2 g.2 g.1 (h.1.trans h.2)⟩

def below (a b : Pieces S U) :=
  ∀ i j u, sandwich (a.x true i j u) (b.x true i j u) ∧
    sandwich (a.y true i j u) (b.y true i j u)

theorem paths_le {n : ℕ} {A B : Fin n → Pieces S U} (le : ∀ z, below (A z) (B z))
    {g : S → ℚ} (hg : ∀ i, 0 ≤ g i) (i : S) (s : Fin n → S) (u : Fin n → U) :
    sandwich (plainPath true g A i s u) (plainPath true g B i s u) ∧
    sandwich (changedPath true g A i s u) (changedPath true g B i s u) := by
  induction n generalizing i with
  | zero => exact ⟨⟨hg i,le_rfl⟩,le_rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (A := fun z => A z.succ) (B := fun z => B z.succ)
      (fun z => le z.succ) (s 0) (fun z => s z.succ) (fun z => u z.succ)
    obtain ⟨x,y⟩ := le 0 i (s 0) (u 0)
    exact ⟨x.mul a,(x.mul b).add (y.mul a)⟩

theorem history_le {n : ℕ} {A B : Fin n → Pieces S U} (le : ∀ z, below (A z) (B z))
    {v g : S → ℚ} (hv : ∀ i, 0 ≤ v i) (hg : ∀ i, 0 ≤ g i)
    {c : ℚ} (hc : 0 ≤ c) (s : Fin (n+1) → S) (u : Fin n → U) :
    historyCost true v g c A s u ≤ historyCost true v g c B s u := by
  obtain ⟨x,y⟩ := paths_le le hg (s 0) (fun z => s z.succ) u
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left x.2 hc) y.2) (hv _)

end


theorem Rank.bill0 (words : List Rank.Letter) (L : Law) (f : Option (Fin 4))
    (i h : FirstState) (m : Fin 15) (p : Miss → ℚ) (hp : ∀ D, 0 ≤ p D) :
    0 ≤ Rank.bill words L f i h m p := by
  unfold Rank.bill
  split
  · dsimp only
    refine mul_nonneg (by positivity) (div_nonneg ?_ (by positivity))
    exact sum_nonneg fun x _ => mul_nonneg (by positivity) (hp _)
  · exact le_rfl

namespace Slots

def exactPlain (s : Slots) (words : List Rank.Letter) (j : ℕ) (z : Fin 11) : Entry where
  pay i h m := Rank.bill words s.law none i h m (s.toll j z i h none)
  pos i h _m := Rank.bill0 _ _ _ _ _ _ _ (s.toll0 j z i h _)

def exactChange (s : Slots) (words : List Rank.Letter) (j : ℕ) (z : Fin 11) : Entry where
  pay i h m := ∑ a, (s.free a * Rank.bill words s.law none i h m (s.toll j z i h (some a)) +
      s.force a * Rank.bill words s.law (some a) i h m (s.toll j z i h none))
  pos i h _m := sum_nonneg fun _a _ => add_nonneg
    (mul_nonneg (s.free0 _) (Rank.bill0 _ _ _ _ _ _ _ (s.toll0 j z i h _)))
    (mul_nonneg (s.force0 _) (Rank.bill0 _ _ _ _ _ _ _ (s.toll0 j z i h _)))

end Slots

theorem cut_le {x y : Entry} (k : Fin 3) (z : Fin 11) (p e : ℕ)
    (i h : FirstState) (m : Fin 15) (le : x.pay i h m ≤ y.pay i h m) :
    sandwich (x.cut k z p e true i h m) (y.cut k z p e true i h m) := by
  unfold Entry.cut
  split
  · exact ⟨x.pos ..,le⟩
  · exact ⟨le_rfl,le_rfl⟩

namespace Rates

def exactFlow (r : Rates) (words : Fin 11 → List Rank.Letter) (v : Front)
    (k : Fin 3) (j p e : ℕ) : Flow :=
  fun z => buildPiece k z p e ((r.slots v j z).exactPlain (words z) j z)
    ((r.slots v j z).exactChange (words z) j z)

theorem lower_flow {r : Rates} {words : Fin 11 → List Rank.Letter}
    (ok : ∀ z, Rank.realized (words z) (r.law z)) (v : Front)
    (k : Fin 3) (j p e : ℕ) (z : Fin 11) :
    below (r.exactFlow words v k j p e z) ((r.inputs v j).pieces k j p e z) := by
  intro i h m
  have hv : Rank.realized (words z) (r.slots v j z).law := ok z
  constructor
  · apply cut_le
    exact Slots.ordinary_le hv j z i h m
  · apply cut_le
    rw [retained]
    exact Slots.modified_le hv j z i h m

theorem lower_history {r : Rates} {words : Fin 11 → List Rank.Letter}
    (ok : ∀ z, Rank.realized (words z) (r.law z)) (v : Front)
    (k : Fin 3) (j p e : ℕ) (start : FirstState → ℚ) (hs : ∀ i, 0 ≤ start i)
    (hg : ∀ b c, 0 ≤ r.guard b c) (s : Fin 12 → FirstState) (u : Fin 11 → Fin 15) :
    historyCost true start (fun i => r.guard (decide (4 ≤ i.2.val)) i.1)
      v.normal (r.exactFlow words v k j p e) s u ≤
    historyCost true start (fun i => r.guard (decide (4 ≤ i.2.val)) i.1)
      v.normal ((r.inputs v j).pieces k j p e) s u :=
  history_le (lower_flow ok v k j p e) hs (fun _i => hg _ _) v.normal0 s u

end Rates


theorem word_contact {k : Fin 3} {q e j : ℕ} (P : Plan q) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (fourth k q)) (hj : j < 36)
    {r : Rates} {words : Fin 11 → List Rank.Letter}
    (ok : ∀ z, Rank.realized (words z) (r.law z)) (v : Front)
    (hg : ∀ d c, 0 ≤ r.guard d c)
    (contact : ∀ t, admissible k q e t →
      fixedValue P k e j b t ≤ pathBill k q
        (r.exactFlow words v k j (past (fourth k q) e) e) true
        (fun i => r.guard (decide (4 ≤ i.2.val)) i.1) v.normal t) :
    FirstCover.value P k e j b ≤
      ((r.inputs v j).makeRow k j (past (fourth k q) e) e hj).cost k q e := by
  refine built_contact P b he hj (r.inputs v j) fun t ht => (contact t ht).trans ?_
  exact Rates.lower_history ok v k j (past (fourth k q) e) e (firstMass k q)
    (firstMass_nonneg k q) hg t.state t.arrivals

#print axioms Rates.lower_history
#print axioms word_contact
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
