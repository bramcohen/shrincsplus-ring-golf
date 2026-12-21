import Uniform2754IncompleteD1Population

namespace Uniform2754.D1.Fresh

/-- Extra anchors in addition to the full population 28, in three width
blocks of 27 dates numbered 1 through 27. -/
def extras : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [],
   [], [], [], [], [14, 21, 25], [14, 21, 25], [16, 23], [14, 20, 24], [13, 18, 22, 25],
   [14, 19, 22, 25], [14, 20, 24], [13, 18, 22, 25], [14, 19, 22, 25], [13, 17, 20, 22, 24, 26], [14, 19, 22, 25], [15, 20, 24], [16, 22], [16, 22],
   [], [], [], [], [], [], [], [], [],
   [], [], [], [], [19], [19], [19], [19], [17, 24],
   [17, 24], [16, 23], [16, 23], [17, 23], [16, 21, 25], [17, 23], [20], [20], [20],
   [], [], [], [], [], [], [], [], [],
   [], [], [], [], [], [], [], [], [],
   [], [], [], [], [], [], [], [], []]

def plan (j : Fin 44) (k : Fin 3) := extras.getD (27*k.val + (j.val-1)) []

theorem planCount :
    extras.length = 81 ∧ (extras.map (fun l => l.length + 1)).sum = 150 ∧
      ∀ l ∈ extras, l.Nodup ∧ ∀ q ∈ l, 4 ≤ q ∧ q < 28 := by decide +kernel

theorem anchorLoad : ∀ j : Fin 44, ∀ k : Fin 3, ∀ a ∈ 28::plan j k, a ≤ 28 := by
  decide +kernel

def bracket (q : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,28)
  | a::as => if q ≤ a then (0,a) else
    let p := bracket q as
    (max a p.1,p.2)

theorem bracketSpec (q : ℕ) (le : q ≤ 28) (l : List ℕ) :
    let p := bracket q l
    p.1 ≤ q ∧ q ≤ p.2 ∧ (p.1 = 0 ∨ p.1 ∈ l) ∧ p.2 ∈ 28::l := by
  induction l with
  | nil => simp [bracket,le]
  | cons a l ih =>
    dsimp only at *
    rw [bracket]
    split
    · rename_i h
      simp [h]
    · rename_i h
      obtain ⟨lo,hi,left,right⟩ := ih
      dsimp only
      refine ⟨max_le (by omega) lo,hi,?_,?_⟩
      · rcases max_choice a (bracket q l).1 with e|e
        · exact .inr (e.symm ▸ List.mem_cons_self)
        rw [e]
        exact left.imp_right (List.mem_cons_of_mem a)
      · rcases List.mem_cons.mp right with e|e
        · simp [e]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

#print axioms bracketSpec
#print axioms planCount
#print axioms anchorLoad
end Uniform2754.D1.Fresh
