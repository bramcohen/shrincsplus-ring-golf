import Uniform2753Node
import Uniform2753Profile
namespace Uniform2753.Bridge
open ShrincsGolfCandidate.Match Uniform2753.Residues Finset
open scoped Classical
noncomputable section
variable {Ω ι : Type} [Fintype Ω] {i : Fin 3}

def Node.Full {l : ℕ} {p : ℝ} (j : Node Ω l p) (o : Ω) :=
  (j.selected o).Nodup ∧ (j.selected o).length = j.T

theorem allPairs {n : ℕ} (a b : Fin n → Fin 1) : cnt a b = n*n := by
  have eq : ∀ x y, a x = b y := fun _ _ => Subsingleton.elim _ _
  have full : (univ.filter (fun p : Fin n × Fin n => a p.1 = b p.2)) = univ := by
    apply Finset.filter_eq_self.mpr
    exact fun _ _ => eq _ _
  rw [cnt,full,card_univ,Fintype.card_prod,Fintype.card_fin]

theorem autoCost (l n t : ℕ) (h : t ≤ n*n) :
    Failed l 1 n t (by decide) = 0 := by
  simp [Failed, allPairs, Nat.not_lt.mpr h, pr]

structure Bottom (Ω : Type) where
  count : ℕ
  size : count ≤ 768
  width : Fin count → ℕ
  widths : ∀ a, width a = 119 ∨ width a = 120
  node : ∀ a, Node Ω (width a) 0
  unit : ∀ a, (node a).m = 1
  enough : ∀ a, (node a).T ≤ (node a).n * (node a).n
  feed : ∀ o a, (∀ b, b < a → (node b).Full o) → (node a).ready o

theorem bottomEnough {m n : ℕ} (a b : Fin n → Fin m) (e : m = 1) :
    cnt a b = n*n := by subst m; exact allPairs a b

theorem Bottom.full (s : Bottom Ω) (o : Ω) (c : ∀ a, ¬(s.node a).clash o)
    (a : Fin s.count) : (s.node a).Full o := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    apply (s.node a).complete o (s.feed o a ih) (c a)
    intro e
    have h := e.2
    rw [bottomEnough _ _ (s.unit a)] at h
    exact Nat.not_lt.mpr (s.enough a) h

structure Network (i : Fin 3) (Ω ι : Type) where
  width : Fin 255 → ℕ
  widths : ∀ a, width a = 119 ∨ width a = 120
  depth : Fin 255 → Fin 8
  node : ∀ a, Node Ω (width a) (localRate (width a) i (depth a))
  bottom : Bottom Ω
  feed : ∀ o a, (∀ b, (bottom.node b).Full o) → (∀ b, b < a → (node b).Full o) → (node a).ready o
  root : Fin 255
  target : (node root).T = offers (i.val+1)
  encode : (Fin (131 * 2^(width root)) × Fin (131 * 2^(width root))) ↪ ι

namespace Network
variable (s : Network i Ω ι)
def clash (o : Ω) :=
  (∃ a ∈ univ, (s.node a).clash o) ∨ (∃ a ∈ univ, (s.bottom.node a).clash o)

theorem collision : pr s.clash ≤ 1/2^86 := by
  have h := pr_exists univ (fun a => (s.node a).clash) (1/2^96)
    (fun a _ => (s.node a).collision (s.widths a))
  have b := pr_exists univ (fun a => (s.bottom.node a).clash) (1/2^96)
    (fun a _ => (s.bottom.node a).collision (s.bottom.widths a))
  refine (pr_or _ _).trans ((add_le_add h b).trans ?_)
  simp only [card_univ,Fintype.card_fin]
  have sz : (s.bottom.count:ℝ) ≤ 768 := by exact_mod_cast s.bottom.size
  linarith

theorem allFull (o : Ω) (c : ¬s.clash o) (h : ∀ a, ¬(s.node a).short o)
    (a : Fin 255) : (s.node a).Full o := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have bot := s.bottom.full o (fun b e => c (.inr ⟨b,mem_univ _,e⟩))
    exact (s.node a).complete o (s.feed o a bot ih) (fun e => c (.inl ⟨a,mem_univ _,e⟩)) (h a)

def lists : Lists i Ω ι :=
  Lists.ofJoins i s.width s.widths s.depth (fun a => (s.node a).short)
    (fun a => (s.node a).asJoin) s.clash s.collision
    (fun o => ((s.node s.root).selected o).map s.encode)
    (by
      intro o c h
      have u := s.allFull o c h s.root
      exact ⟨u.1.map s.encode.injective, by rw [List.length_map,u.2,s.target]⟩)

theorem price [Nonempty Ω] [Fintype ι] [DecidableEq ι]
    (e : Uniform2753.Fold.Row.Ranking i.succ) (t : ℕ) (ht : t < newCT (i.val+1)) :
    pr (s.lists.toSearch (Uniform2753.Fold.Row.makeRanks i.succ e t ht)).failed ≤
      (Alt131.pL (i.val+1):ℝ) := boundForRanks s.lists e t ht
#print axioms price
end Network
end
end Uniform2753.Bridge
