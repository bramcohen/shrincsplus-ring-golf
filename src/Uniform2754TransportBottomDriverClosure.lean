import Uniform2754TransportBottomDriverReady
import Uniform2754TransportBottomDriverResolver
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000

variable {sz : Sizes} {K A : Type}

def closure (seed : K × Coord → Bool) (i : K × Coord) :=
  decide (∀ r, Forward r → (∀ j, seed j = true → r j = true) → r i = true)

theorem enlarges (seed : K × Coord → Bool) (i : K × Coord) (h : seed i = true) :
    closure seed i = true := by
  apply decide_eq_true
  exact fun _ _ hr => hr i h

theorem forward (seed : K × Coord → Bool) : Forward (closure seed) := by
  intro j hj
  apply decide_eq_true
  intro r closed ge
  apply closed
  have pass (i) (hi : closure seed i = true) := of_decide_eq_true hi r closed ge
  rcases j with ⟨k,⟨b,c,d⟩|⟨b,d⟩⟩
  · simp only [availableInputs] at hj ⊢
    split at hj <;> rename_i h
    · rw [dif_pos h]
      exact pass _ hj
    contradiction
  · simp only [availableInputs] at hj ⊢
    split at hj <;> rename_i h
    · rw [dif_pos h]
      exact pass _ hj
    rw [dif_neg h]
    exact ⟨pass _ hj.1,pass _ hj.2⟩

abbrev Grants (sz : Sizes) (K : Type) := History sz → Message → K × Coord → Bool
variable (g : Grants sz K)

def publicSet : History sz → K × Coord → Bool
  | [] => fun _ => false
  | .read .. :: es => publicSet es
  | .issue m _ :: es => closure (fun i => publicSet es i || g es m i)

theorem public_forward (es : History sz) : Forward (publicSet g es) := by
  induction es with
  | nil =>
    intro j hj
    rcases j with ⟨k,⟨b,c,d⟩|⟨b,d⟩⟩ <;> simp [availableInputs,publicSet] at hj
  | cons a es ih =>
    cases a with
    | issue => exact forward _
    | read => exact ih

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Output K → Label → Extra) (p : Service sz (K × Coord))

def install : Service sz (K × Coord) where
  grant es m := closure (fun i => publicSet p.grant es i || p.grant es m i)
  sign := p.sign
  answer es q v := resolver w a u draw v q (p.answer es q v)

variable (pg : Programs sz) (sk : SecretKey) (h : Hash) (t : Raw sz Bool)

theorem accessible (n : ℕ) :
    let s := real pg sk h (install w a u draw p) t n
    s.2 = publicSet p.grant s.1.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let srv := install w a u draw p
    change (real pg sk h srv t n).2 = publicSet p.grant (real pg sk h srv t n).1.2 at ih
    have he : real pg sk h srv t (n+1) = follow pg sk h srv (real pg sk h srv t n) :=
      walk_step pg sk h srv ((t,[]),fun _ => false) n
    intro s
    change (real pg sk h srv t (n+1)).2 = publicSet p.grant (real pg sk h srv t (n+1)).1.2
    rw [he]
    generalize real pg sk h srv t n = z at ih ⊢
    rcases z with ⟨⟨b,es⟩,r⟩
    change r = publicSet p.grant es at ih
    subst r
    funext j
    cases b with
    | done | ask => simp [follow,honest,Service.offer,publicSet]
    | sign m k =>
      simp only [follow,honest,srv,Service.offer,publicSet,install]
      cases e : publicSet p.grant es j with
      | false => simp
      | true =>
        exact (enlarges (fun i => publicSet p.grant es i || p.grant es m i) j
          (by simp [e])).symm

#print axioms accessible
end
end Uniform2754.Compiler
