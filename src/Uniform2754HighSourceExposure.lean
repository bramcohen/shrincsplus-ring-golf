import Uniform2754HighSourceDirections
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- An event may depend on the full rank and owner and on directions before r. -/
def Exposed (_k : Fin 3) (r : ℕ) (H : Ticket → Prop) : Prop :=
  ∀ a, r ≤ a → ∀ n (x : Ticket) (b : Bits n), H x → H (Wide.replace x a b)

variable {k : Fin 3} {r t : ℕ} {H G : Ticket → Prop}

theorem Exposed.later (h : Exposed k r H) (u : r ≤ t) : Exposed k t H :=
  fun a ha => h a (u.trans ha)

theorem Exposed.both (h : Exposed k r H) (g : Exposed k r G) :
    Exposed k r (fun x => H x ∧ G x) :=
  fun a ha n x b e => ⟨h a ha n x b e.1,g a ha n x b e.2⟩

theorem exposedSite (k : Fin 3) (ht : t≤46) (s : Site) :
    Exposed k t (fun x => (Event.path k x).site t=s) := by
  intro a ha n x b e
  rw [Wide.start k x a b ha ht]
  exact e

theorem exposedDir (k : Fin 3) (ht : t<46) (d : Bool) :
    Exposed k (t+1) (fun x => Event.turn x t=d) := by
  intro a ha n x b e
  rw [Wide.before x a b ha ht]
  exact e

theorem exposedRank (k : Fin 3) (r : ℕ)
    (f : Fin 64 → _root_.Alias29.Digest.Ranks → Prop) :
    Exposed k r (fun x => f x.1.1 x.2) := by
  intro a ha n x b e
  rw [Wide.owner,Wide.ranks]
  exact e

theorem pointAfter (h : Exposed k r H) (u : r≤t) (v : t≤46) (s : Site) :
    probability (fun x => H x ∧ (Event.path k x).site t=s) ≤
      probability H * (1/2^(min 11 (t-r))) := by
  have eq : t-min 11 (t-r)+min 11 (t-r)=t := by omega
  have z := Wide.pointCount k (n:=min 11 (t-r)) (a:=t-min 11 (t-r)) (by omega)
    (min_le_left ..) s H (h _ (by omega) _)
  rw [eq] at z
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  have eg (x : Ticket) : Masks.ind (H x ∧ (Event.path k x).site t=s) =
      if H x ∧ (Event.path k x).site t=s then (1:ℚ) else 0 := by
    unfold Masks.ind;split_ifs <;> rfl
  simp only [probability,avg,eg]
  unfold Masks.ind
  rw [←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast z

theorem bitAfter (h : Exposed k t H) (v : t<46) (s : Site)
    (fixed : ∀ x, H x → (Event.path k x).site t=s) (b : Bool) :
    probability (fun x => H x ∧ Event.turn x t=b) ≤ probability H * (1/2) := by
  have q := pointAfter h (Nat.le_succ t) v (step s b)
  rw [show min 11 (t+1-t)=1 by omega,pow_one] at q
  refine le_trans ?_ q
  apply probMono
  intro x e
  refine ⟨e.1,?_⟩
  rw [Path.follows,fixed x e.1]
  exact congrArg (step s) e.2
#print axioms pointAfter
#print axioms bitAfter
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
