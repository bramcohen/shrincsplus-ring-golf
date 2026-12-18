import Alias29PinWideTicket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {u b : ℕ} {key : X → Fin u} {U V Z : Finset X} {v : Status} {M N : ℚ}
def nameAfter (v : Status) : Option Ticket → Status
  | none => normalize v
  | some _ => .pending
def ticketQuote (v : Status) (u : ℕ) : Option Ticket → Bool → ℚ
  | none => basicWeight v 1
  | some t => t.fee 32 (t.rate u 8 v)
theorem normalScale (v : Status) (N : ℚ) :
    basicWeight v N = fun e => N*basicWeight v 1 e := by
  funext e;cases e <;> simp [basicWeight,assigned,mul_ite]
theorem smaller (h : Paired.History p key w V b N v) (s : Z ⊆ V) :
    Paired.History p key w Z b N v := by
  refine ⟨fun a ha => h.1 a (s ha),?_⟩
  cases v with
  | centered => exact sparseMono p h.2 s le_rfl
  | pending => exact ⟨sparseMono p h.2.1 s le_rfl,fun a ha => h.2.2 a (s ha)⟩
  | released a i r m =>
    obtain ⟨sp,ha,hi,ok,l,k⟩ := h.2
    exact ⟨sparseMono p sp s le_rfl,ha,hi,ok,fun x hx => l x (s hx),
      fun x hx y hy => k x (s hx) y (s hy)⟩
theorem enroll (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w U 8 M v) (sub : V ⊆ U) (ne : V.Nonempty)
    (s : Z ⊆ V) {r : Choice} {m : Bool}
    (model : ∀ x ∈ V, Choice.Matches (p x) w 32 r)
    (next : Paired.History p key w V 9 N (v.after 8 r m))
    (o : Option Ticket) (dark : ∀ t,o=some t → r.shape=.dark)
    (hit : ∀ t,o=some t → ∀ a ∈ Z,t.keeps 32 (p a) w) :
    Port p key w Z (nameAfter (v.after 8 r m) o)
      (fun e => N*ticketQuote (v.after 8 r m) u o e) := by
  cases o with
  | none =>
    simp only [ticketQuote,nameAfter,←normalScale]
    exact .regular (smaller next s)
  | some t =>
    have a := dark t rfl
    have d : r.run=.dark := by cases r <;> first | exact a | rfl
    have md : ∀ x ∈ V,Models (p x) w (4*8) .dark := fun x hx => d ▸ (model x hx).1
    rw [Status.after,if_pos a] at next ⊢
    have before := darkOld old sub ne md next
    have h := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw before)
    exact t.port (s:=32) (by decide) (t.load hw before (by decide) le_rfl h s (hit t rfl)) (hit t rfl)
#print axioms enroll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
