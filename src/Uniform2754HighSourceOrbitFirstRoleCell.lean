import Uniform2754HighSourceOrbitFirstRolePrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

theorem averageSum {X : Type} (s : Finset X) (c : X → Ticket → ℚ) :
    avg (fun y => ∑ x∈s,c x y) = ∑ x∈s,avg (c x) := by
  unfold avg
  rw [sum_comm, sum_div]

structure Cell (n : ℕ) (k : Fin 3) (t : ℕ) where
  Q : Ticket → Prop
  H : Family n
  D : Fin n → Option Spot
  S : Finset (Fin n)
  v : Fin n → Role
  bs : List Bool
  pay : Offers t D S v
  someRole : S.Nonempty
  valid : ∀ i∈S,legal (v i)
  vis : ∀ i,Exposed k t (H i)
  time : ∀ i,t+stamp D i≤46
  early : ∀ i,stamp D i≤11
  target : Exposed k 25 Q
  late : bs.length=10

namespace Cell
variable (d : Cell n k t)
def row (f : FrameOf) (g : ℤ) (x : Ticket) (b : Bucket n) :=
  (d.Q x ∧ turns x 36 d.bs) ∧
  joint k 36 false (held k f t g d.H d.D) d.S d.v ((Event.path k x).site 36) b

def cost (f : FrameOf) (g : ℤ) :=
  probability d.Q / 1024 * (probability (history (held k f t g d.H d.D)) * quote d.pay)

theorem one (cut : t≤36) (f : FrameOf) (g : ℤ) :
    avg (fun x => probability (d.row f g x)) ≤ d.cost f g := by
  refine le_trans (avgMono ?_) (bill (f:=f) (g:=g) d.pay d.someRole d.valid
    d.vis d.time d.early cut d.target (by decide) d.bs d.late)
  intro x
  by_cases m : d.Q x ∧ turns x 36 d.bs
  · rw [show Masks.ind (d.Q x ∧ turns x 36 d.bs)=1 by simp [Masks.ind,m],one_mul]
    exact probMono fun _ z => z.2
  have none : d.row f g x = fun _ => False := by
    funext b; exact propext ⟨fun u => m u.1,False.elim⟩
  simp only [none,probability,Masks.ind,if_neg m,zero_mul,if_false,avgConst,le_refl]

theorem union {I : Type} (cut : t≤36) (U : Finset I) (C : I → Cell n k t)
    (P : Ticket → Bucket n → Prop)
    (cov : ∀ x b,P x b → ∃ i∈U,(C i).row f g x b) :
    avg (fun x => probability (P x)) ≤ ∑ i∈U,(C i).cost f g := by
  refine le_trans ?_ (sum_le_sum (s:=U) (fun i _ => (C i).one cut f g))
  rw [←averageSum]
  exact avgMono fun x => bucketUnion _ U (fun i => (C i).row f g x) _
    (cov x) (fun _ _ => le_rfl)
#print axioms union
end Cell
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
