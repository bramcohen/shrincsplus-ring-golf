import Alias29PinPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {b t u : ℕ}
    {key : X → Fin u} {w : Path} {g : Status}
def startPin (u b t : ℕ) : Status → ℚ
  | .centered => siteRate (t-4*b)
  | .pending => ((ceiling (u*2^t)-2^t/2049:ℕ):ℚ) / (2^t*((u-1:ℕ):ℚ))
  | .released a i rad mark => siteRate (t-(4*a+i+1))/prepaid rad mark
def ready (b t : ℕ) : Status → Prop
  | .centered => 4*b≤t
  | .pending => True
  | .released a i _ _ => 4*a+i+1≤t
theorem initialPin (hw : (w.site 0).val < u)
    (old : Paired.History p key w S b M g) (sub : T ⊆ S) (ht : ready b t g) (he : t≤44)
    {y : Site} (c : ∀ v ∈ T, (p v).site t=y) :
    Sparse p blank T t (M*startPin u b t g) := by
  cases g with
  | centered => exact pin old.2 sub ht he (fun v hv => (old.1 v (sub hv)).mpr rfl) c
  | pending =>
    have h := ownerPin old.2.1 sub hw he (fun v hv => old.2.2 v (sub hv)) c
    apply sparseMono p h (Subset.refl _)
    unfold startPin;exact le_of_eq (by ring)
  | released a i rad mark =>
    by_cases e : T.Nonempty
    · obtain ⟨v,hv⟩ := e
      have same := old.2.2.2.2.2.2
      have h := pin old.2.1 sub ht he (fun x hx => same x (sub hx) v (sub hv)) c
      apply sparseMono p h (Subset.refl _)
      unfold startPin;exact le_of_eq (by ring)
    intro U h _
    have z : U=∅ := eq_empty_of_forall_notMem (fun x hx => e ⟨x,h hx⟩)
    have h0 := sparseNonneg p old.2.1
    rw [z,card_empty,Nat.cast_zero,zero_mul,startPin,←mul_div_assoc,mul_div_right_comm]
    exact mul_nonneg h0 (by unfold siteRate;positivity)

abbrev Pin := ℕ × Site
def visits (a : Path) (l : List Pin) := ∀ e ∈ l, a.site e.1=e.2
def valid : ℕ → List Pin → Prop
  | _,[] => True
  | s,e::l => s≤e.1 ∧ e.1≤44 ∧ valid e.1 l
def factor : ℕ → List Pin → ℚ
  | _,[] => 1
  | s,e::l => siteRate (e.1-s)*factor e.1 l
theorem chain (old : Sparse p blank T t M) {y : Site} (c : ∀ v ∈ T, (p v).site t=y)
    (l : List Pin) (hl : valid t l) (h : ∀ x ∈ T, visits (p x) l) :
    (T.card:ℚ) ≤ M*factor t l := by
  induction l generalizing t y M with
  | nil => rw [factor,mul_one];exact sparseCount old
  | cons e l ih =>
    rw [valid] at hl
    have v (x : X) (hx : x ∈ T) := h x hx e List.mem_cons_self
    have z := pin old (Subset.refl _) hl.1 hl.2.1 c v
    rw [factor,←mul_assoc]
    exact ih z v hl.2.2 (fun x hx a ha => h x hx a (List.mem_cons_of_mem _ ha))
#print axioms initialPin
#print axioms chain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
-- probe orig032 1231
