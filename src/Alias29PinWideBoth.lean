import Alias29PinWideCombo
import Alias29PinWideDouble
import Alias29PinWideTwelve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {q z u : ℕ} {key : X → Fin u} {M N A : H → ℚ} {V Z : H → Finset X}
    {r b : H → Run} {T : ℕ → ℕ → ℚ}
def pairCost (g : H → Status) (u : ℕ) (o : Bids H) (T : ℕ → ℕ → ℚ) :=
  amount (fun j => pairWeight (g j) u (o.1 j) (o.2 j))
    (fun j => pairStatus (g j) (o.1 j) (o.2 j)) T
def post (g : H → Status) (r b : H → Run) :=
  plainAfter (plainAfter g 7 r (fun _ => true)) 8 b (fun _ => true)
def pairFunds (u q z : ℕ) (T : ℕ → ℕ → ℚ) (g : H → Status) (r b : H → Run)
    (P : Row H 7 → Row H 8 → ℚ) :=
  ∀ x y,∀ E : Finset (Bids H), (∀ o ∈ E,accepted q z r b x y o) →
    ∑ o ∈ E,pairCost (post g r b) u o T ≤ P x y
theorem pairAvg (a : H → Path) (w : Path) (q z : ℕ) :
    portion a w 7 q z * (portion a w 8 q z * finalValue w a) =
      avg fun x : Row H 7 => avg fun y : Row H 8 =>
        Masks.ind (twoPermits a w q z x y) * finalValue w a := by
  rw [portion,portion,←avgRight]
  apply congrArg avg
  funext x
  rw [←avgRight,←avgTimes]
  apply congrArg avg
  funext y
  unfold Masks.ind twoPermits
  split_ifs <;> simp_all
theorem pairFunded [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty)
    (mv : ∀ j,∀ x ∈ V j,Models (p x) w 28 (r j))
    (mz : ∀ j,∀ x ∈ Z j,Models (p x) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (plainAfter g 7 r (fun _ => true) j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j) (post g r b j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    {P : Row H 7 → Row H 8 → ℚ} (price : pairFunds u q z T g r b P) :
    (∑ a ∈ Fintype.piFinset Z,portion (p ∘ a) w 7 q z *
      (portion (p ∘ a) w 8 q z * finalValue w (p ∘ a))) ≤
      (∏ j,N j)*avg (fun x => avg (P x)) := by
  simp only [pairAvg,←sumAvg8,←avgTimes]
  apply avgMono;intro x
  apply avgMono;intro y
  obtain ⟨E,l,e⟩ := combo (p:=p) (w:=w) Z (r:=r)
    (fun j a ha => mv j a (sz j ha)) mz x y q z
  have nn (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (next j))
  refine e.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (price x y E l) (prod_nonneg fun j _ => nn j)))
  rw [mul_sum]
  apply sum_le_sum
  intro o ho
  rw [pairCost,←amountScale]
  refine mixedCost hu hw (key:=key) ?_ T cap
  intro j
  exact double hu hw (old j) (sv j) (nv j) (sz j) (nz j) (filter_subset _ _)
    (mv j) (mz j) (mid j) (next j) (o.1 j) (o.2 j)
    (fun t ht => ⟨(l o ho).1.2 j t ht,(l o ho).2.2 j t ht⟩) ((l o ho).2.1.2 j)
    (fun t ht _ hx => (mem_filter.mp hx).2.1 t ht)
    (fun t ht _ hx => (mem_filter.mp hx).2.2 t ht)
#print axioms pairFunded
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
