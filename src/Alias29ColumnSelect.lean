import Alias29ColumnRoot
import Alias29TreeCommon
namespace Alias29.Shortage.Final
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 950000
set_option exponentiation.threshold 10000
noncomputable section

def clean {A : Type} (h : Hash) (prog : OracleComp HashSpec A) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => q ∉ book ∧ next (h q)) prog

variable {D : Finset Query} {A : Type}
theorem clean_eval {x y : D → Ans} (e : Agree x y) (p : OracleComp HashSpec A)
    (hc : clean (table x) p) : evalWithAnswerFn (table y) p = evalWithAnswerFn (table x) p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q ∉ book ∧ clean (table x) (k (table x q)) at hc
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind]
    change evalWithAnswerFn (table y) (k (table y q)) =
      evalWithAnswerFn (table x) (k (table x q))
    rw [e.same q hc.1]
    exact ih _ hc.2

variable {d : Startup.Plan A} {sk : SecretKey}
def Clear (D : Finset Query) (d : Startup.Plan A) := ∀ x : D → Ans, clean (table x) d.root
theorem stable_pair (h : Clear D d) : Stable (Tree.projected d) D := by
  intro x y e
  simp only [pair,Tree.projected,evalWithAnswerFn_map,clean_eval e _ (h x)]

def replace (inc : book ⊆ D) (h : Clear D d) (x : D → Ans) (a : Ans) :=
  (placement (Tree.projected d) inc (stable_pair h)).install x (fun _ => a)

theorem unchanged (inc : book ⊆ D) (h : Clear D d) (x : D → Ans) (a : Ans) :
    evalWithAnswerFn (table (replace inc h x a)) d.root = evalWithAnswerFn (table x) d.root := by
  refine clean_eval ?_ _ (h x)
  intro j hj
  apply dif_neg
  rintro ⟨u,e⟩
  apply hj
  rw [← e]
  exact final_mem _

variable {ctx : A → RiscvZkvm.Rv64.MachineState → Prop}

theorem selected (inc : book ⊆ D) (h : Clear D d) (run : Tree.Shared d ctx sk)
    (x : D → Ans) (a : Ans) (v : A) (good : evalWithAnswerFn (table x) d.root = some v) :
    let y := replace inc h x a
    evalWithAnswerFn (table y) d.root = some v ∧
    (evalWithAnswerFn (table y) (candidate.run .keygen sk)).output =
      some (Pk.pkRootOf (d.left v,d.right v) a) := by
  intro y
  refine ⟨(unchanged inc h x a).trans good,?_⟩
  have eq := actual _ (Tree.key run) inc (stable_pair h) x a
  have ep : pair (Tree.projected d) x = (d.left v,d.right v) := by
    simp only [pair,Tree.projected,evalWithAnswerFn_map,good]
    rfl
  rw [ep] at eq
  exact eq

theorem checked (inc : book ⊆ D) (h : Clear D d) (run : Tree.Shared d ctx sk)
    (x : D → Ans) (a : Ans) (v : A) (good : evalWithAnswerFn (table x) d.root = some v)
    (hl : (d.left v).toNat < Alt131.radix)
    (eq : (d.left v).toNat%524288 = (d.right v).toNat%524288) :
    let y := replace inc h x a
    ∃ pk, (evalWithAnswerFn (table y) (candidate.run .keygen sk)).output = some pk ∧
      pk.toNat = Alt131.residue (d.left v).toNat (d.right v).toNat + 5*(reduce a).val ∧
      Alt131.checkedJoin pk.toNat (d.right v).toNat ((d.left v).toNat/524288/5) =
        some (d.left v).toNat := by
  intro y
  refine ⟨_,(selected inc h run x a v good).2,?_,?_⟩
  · rw [Pk.pkRootOf_nat]; rfl
  · apply (_root_.Alias29.Wire.top_exact _ _ _ _).mpr
    refine ⟨hl,eq,rfl,?_⟩
    rw [Pk.pkRootOf_nat]
    change _ = (Alt131.residue (d.left v).toNat (d.right v).toNat + 5 * (reduce a).val) % 5
    unfold Alt131.residue
    omega
#print axioms checked
end
end Alias29.Shortage.Final
