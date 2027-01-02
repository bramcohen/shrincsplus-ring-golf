import HT3LaunchImageCalls
import LeafRetained
import HonestCompressionBlocks
import Top2752Leaves
import HT3MarksChain
import HT3Marks2752
import HT3CoeffGroup
import LeafTreeRun

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
namespace Alias29.U2752.SignerLog.LeafSeek
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Asked (calls)
open HT3.Launch.Group (CallTrace)
open Retained (Trace)
def actual (h : Hash) (s : MachineState) (k : ℕ) :=
  calls h (Riscv.execute (LeafMark.Mode.image .sign) k s)

structure Part (h : Hash) (s t : MachineState) (k : ℕ) (xs : List Query) : Prop where
  run : Trace h s t k
  sub : xs.Sublist (actual h s k)

variable {s t u : MachineState} {h : Hash} {j k c b : ℕ} {xs ys : List Query}

theorem Part.empty (a : Trace h s t k) : Part h s t k [] := ⟨a,List.nil_sublist _⟩

theorem Part.trans (a : Part h s t j xs) (d : Part h t u k ys) :
    Part h s u (j+k) (xs++ys) := by
  refine ⟨a.run.trans d.run,?_⟩
  obtain ⟨_,_,p⟩ := a.run
  unfold actual
  rw [Nat.add_comm j k,(CallTrace.of_run p).path]
  exact a.sub.append d.sub

theorem Part.before (a : Trace h s t j) (d : Part h t u k ys) :
    Part h s u (j+k) ys := (Part.empty a).trans d

theorem Part.after (a : Part h s t j xs) (d : Trace h t u k) :
    Part h s u (j+k) xs := by
  simpa only [List.append_nil] using a.trans (Part.empty d)

theorem count {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    (calls h p).length = Alias29.Contest.calls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change (q :: calls h (k (h q))).length = 1 + Alias29.Contest.calls h (k (h q))
    rw [List.length_cons, ih (h q), Nat.add_comm]

theorem actual_le (r : LeafMark.Runs .sign h s t k c b) : (actual h s k).length ≤ b := by
  have ex := r 0
  rw [Nat.zero_add] at ex
  have eq : (evalWithAnswerFn h (Riscv.execute (LeafMark.Mode.image .sign) k s)).compressions =
      b + 0 := congrArg Execution.compressions ex
  rw [Riscv.execute_compressions,Alias29.Contest.compBlocks_eq_calls_add,Nat.add_zero] at eq
  unfold actual
  rw [count,← eq]
  exact Nat.le_add_right _ _

theorem exact_leaves {sk : SecretKey} (r : LeafMark.Runs .sign h s t k c 380723)
    (a : Part h s t k (calls h (Top.leaves sk))) :
    actual h s k = calls h (Top.leaves sk) := by
  apply Eq.symm
  apply a.sub.eq_of_length
  exact Nat.le_antisymm a.sub.length_le (by rw [count,Top.leaves_calls]; exact actual_le r)
end
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark Signer.HT3Marks
open Uniform2752.Asked (calls calls_bind calls_pure)
open HT3.Launch.Group (CallTrace)
variable {s t u : MachineState} {f d k n : Nat} {x : Node} {es : List Node} {h : Hash}

theorem packet_calls (pc : s.pc = Mode.header .sign) (ports : Ports s)
    (st : s.getReg .x29 = BitVec.ofNat 64 k) (ctx : Context s f d es)
    (pkt : Packet s x (pair d k es)) (hd : d < 22) (hk : k < 128) (h : Hash) :
    ∃ t, Part h s t 19 [Top.stepQuery f d k es x] := by
  obtain ⟨u,su,_,op,p,valid,query,_,_⟩ := header_tree pc ports
  obtain ⟨t,run,_⟩ := answer_packet pc ports st ctx pkt hd hk h
  rw [pkt.query ctx.baseReg st ctx.tree hk] at query
  have one := (CallTrace.single su op p.mode valid query run (by decide)).path 0
  rw [Nat.zero_add] at one
  refine ⟨t,⟨_,_,run⟩,?_⟩
  unfold actual
  rw [one]
  exact List.Sublist.refl _

theorem round_calls (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) (h : Hash) :
    ∃ t, Part h s t (Retained.price d k) [Top.stepQuery f d k es x] ∧
      AtMark t f d (k+1) es (advance h f d k es x) := by
  obtain ⟨u,path,pc,ports,st,ctx,pkt,_⟩ := prepare a hf hd hk h
  have limit : k < 128 := by unfold LeafMark.last at hk; split at hk <;> omega
  obtain ⟨t,ut⟩ := packet_calls pc ports st ctx pkt hd limit h
  have part := Part.before path ut
  rw [show 6 + (2 + Retained.extra d k) + 19 = Retained.price d k by
    unfold Retained.price; omega] at part
  obtain ⟨v,range,next,_⟩ := Signer.HT3Marks.round a hf hd hk h
  have eq := part.run.unique range.trace
  subst v
  exact ⟨t,part,next⟩

theorem suffix_calls (a : AtMark s f d k es x) (hf : f < 412) (hd : d < 22)
    (h : Hash) (stop : k+n = LeafMark.last d) :
    ∃ t, Part h s t (Fold.total (Retained.price d) k n + 15)
      (calls h (Top.chain f d es k n x)) := by
  induction n generalizing s k x with
  | zero =>
    rw [Nat.add_zero] at stop
    subst k
    obtain ⟨t,range,_⟩ := terminal a hf hd h
    rw [Top.chain,calls_pure]
    exact ⟨t,Part.empty range.trace⟩
  | succ n ih =>
    obtain ⟨u,su,next⟩ := round_calls a hf hd (by omega) h
    obtain ⟨t,ut⟩ := ih next (by omega)
    refine ⟨t,?_⟩
    simp only [Top.chain,calls_bind,calls_pure,List.append_nil]
    rw [Fold.total,Nat.add_assoc]
    exact su.trans ut

theorem chain_calls (q : LeafAll.Chain .sign h s u f n d t)
    (hf : f < 412) (hd : d < 22) (ctx : Context t f d es)
    (node : NodeRegs t .x13 .x14 .x15 x) :
    Part h s u (22+46*n + LeafAll.instr .sign d)
      (calls h (Top.chain f d es 0 (Top.width d - 1) x)) := by
  obtain ⟨v,part⟩ := suffix_calls ⟨q.ready,ctx,node⟩ hf hd h (Nat.zero_add _)
  have cost : Fold.total (Retained.price d) 0 (LeafMark.last d) + 15 =
      LeafAll.instr .sign d := by
    rw [LeafAll.instr, dif_pos hd]
    exact Retained.prices ⟨d,hd⟩
  rw [cost] at part
  have body : Retained.Trace h t u (LeafAll.instr .sign d) := ⟨_,_,q.body⟩
  have eq := part.run.unique body
  subst v
  rw [← Signer.HT3Disclose.last_eq]
  exact Part.before ⟨_,_,LeafAll.steps q.setupRun⟩ part
end
section
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark Signer.HT3Marks
open Uniform2752.Asked (calls calls_bind calls_pure)
open LeafAll (digits leafSteps)
variable {s t : MachineState} {f d n X count g j : Nat} {es : List Node} {h : Hash}

theorem via_calls (path : LeafAll.Via .sign h f n d s t)
    (stop : d+count = 22) (a : Inputs s f n X) (ends : Ends s d es) :
    Part h s t (LeafAll.chainSteps .sign n d count)
      (calls h (Top.chains f (coefsOf n X) count d es)) := by
  induction path generalizing es count with
  | endAt u =>
    have : count = 0 := by omega
    subst count; rw [Top.chains,calls_pure]; exact Part.empty (Retained.Trace.refl _ _)
  | @next d s u t v hd q rest ih =>
    cases count with
    | zero => omega
    | succ count =>
      have m := from_table q hd a ends
      have head := chain_calls q a.bound hd (a.context q hd ends) (a.initial q hd)
      have tail := ih (count := count) (by omega) (a.next q hd) (ends.extend q hd m.endpoint)
      rw [show LeafAll.chainSteps .sign n d (count+1) =
          22+46*n + LeafAll.instr .sign d + LeafAll.chainSteps .sign n (d+1) count by
        simp only [LeafAll.chainSteps,Nat.mul_succ,Fold.total]; omega]
      simp only [Top.chains,calls_bind,calls_pure,List.append_nil]
      exact head.trans tail

theorem leaf_calls (entry : LeafAll.Entry .sign s g j) (hj : j < LeafMark.size g)
    (tree : s.getMem 0x2008 = 0) (table : LeafPoly.Coefficients s (digits g) X)
    (h : Hash) : ∃ t, Built h s t g j X ∧ Part h s t (leafSteps .sign g j)
      (calls h (Top.leafMarks (12*g+j) (coefsOf (digits g) X))) := by
  obtain ⟨u,v,t,_,_,_,_,heq,setup,inp,ends0,path,finish,built⟩ := run_parts entry hj tree table h
  exact ⟨t,built,heq ▸ (Part.before ⟨_,_,LeafAll.steps (m := .sign) setup⟩
    (via_calls path rfl inp ends0)).after ⟨_,_,LeafAll.steps (m := .sign) finish⟩⟩
end
section
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark Signer.HT3Coeff
open Uniform2752.Asked (calls)
open LeafAll (digits prologue ordinarySteps leafSteps extra)
variable {s t u : MachineState} {g j n X : Nat} {h : Hash} {seed : BitVec 128}

def portion (h : Hash) (g : Nat) (co : List Nat) : Nat → Nat → List Query
  | _, 0 => []
  | j, n+1 => calls h (Top.leafMarks (12*g+j) co) ++ portion h g co (j+1) n

theorem portion_calls (n : Nat) (cur : LeafAll.Entry .sign s g j)
    (stop : j+(n+1) = LeafMark.size g) (table : Table s g X) (h : Hash) :
    ∃ t, Part h s t (ordinarySteps .sign g * (n+1) + extra g)
      (portion h g (coefsOf (digits g) X) j (n+1)) := by
  induction n generalizing s j with
  | zero =>
    obtain ⟨t,_,a⟩ := leaf_calls cur (by omega) table.tree table.coeff h
    have tailCost : exitCost g j = 22 + extra g := by
      rw [exitCost,if_neg (show ¬ j+1 < LeafMark.size g by omega),extra]
      split <;> rfl
    have cost : leafSteps .sign g j = ordinarySteps .sign g * (0+1) + extra g := by
      rw [leafSteps,tailCost,ordinarySteps,Nat.mul_one]
      exact (Nat.add_assoc _ _ _).symm
    rw [cost] at a
    rw [portion,portion,List.append_nil]
    exact ⟨t,a⟩
  | succ n ih =>
    have more : j+1 < LeafMark.size g := by omega
    obtain ⟨u,q,a⟩ := leaf_calls cur (by omega) table.tree table.coeff h
    obtain ⟨t,tail⟩ := ih (q.actual.next_leaf more) (by omega) (table.next q.actual)
    have cost : leafSteps .sign g j = ordinarySteps .sign g := by
      rw [leafSteps,exitCost,if_pos more]
      rfl
    rw [cost] at a
    rw [Nat.mul_succ _ (n+1), Nat.add_comm _ (ordinarySteps .sign g),Nat.add_assoc,portion]
    exact ⟨t,a.trans tail⟩

theorem from_answers_calls {as : List (BitVec 256)}
    (q : TreeLeaf.Coefficients (prologue .sign) s g as) (hg : g < 35)
    (path : Retained.Trace h s t (LeafAll.groupSteps .sign g)) :
    Part h s t (LeafAll.groupSteps .sign g)
      (portion h g (coefsOf (digits g) (joinAns as)) 0 (LeafMark.size g)) := by
  obtain ⟨u,convert,c⟩ := LeafAll.convert (LeafAll.CoeffEntry.of_prf q)
  have size : 0 < LeafMark.size g := by unfold LeafMark.size; omega
  obtain ⟨v,tail⟩ := portion_calls (LeafMark.size g - 1) c.first (by omega) (converted q c).1 h
  rw [show LeafMark.size g - 1 + 1 = LeafMark.size g by omega] at tail
  have part := Part.before (Retained.ordinary convert) tail
  have eq := part.run.unique path
  subst v
  exact part
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Asked (calls calls_bind calls_pure)
open Alias29.Images.FieldTree
variable {s t u : MachineState} {h : Hash} {seed : BitVec 128} {g : Nat}
  {α : Type} {A : OracleComp HashSpec α}

private theorem same_calls {R : Execution → α → Nat → Nat → Prop}
    {x : OracleComp HashSpec Execution} (sim : ExecSim R x A) :
    calls h x = calls h A := by
  induction sim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: calls h (f (h q)) = q :: calls h (g (h q))
    rw [ih]

theorem exact_sim {im : Image} {M : Nat} {P : MachineState → α → ExecCost → Prop}
    (sim : SimRun im s A M P) (eq : ∀ t a c, P t a c → c.steps = M) (h : Hash) :
    calls h (Riscv.execute im M s) = calls h A := by
  have cut : ExecSim (fun _ _ _ _ => True) (Riscv.execute im M s) A := by
    rw [← bind_pure A]
    apply sim M le_rfl pure
    rintro t a c ⟨post,_⟩ _
    rw [eq t a c post,Nat.sub_self,Riscv.execute]
    exact .pure trivial
  exact same_calls cut

def batch (h : Hash) (seed : BitVec 128) (g : Nat) :=
  calls h (coefsM seed 3 0 g) ++
    portion h g (evalWithAnswerFn h (coefsM seed 3 0 g)) 0 (LeafMark.size g)

theorem batch_calls (q : LeafAll.Part .sign h seed g s u t) :
    Part h s t (LeafAll.partSteps .sign g) (batch h seed g) := by
  have sim := TreeLeaf.run_group TreeLeaf.signer_at q.ready q.bound q.key
  have eq := exact_sim sim (fun _ _ _ p => congrArg ExecCost.steps p.2.2) h
  have a : Part h s u (TreeLeaf.groupCost g).steps (calls h (coefsM seed 3 0 g)) := by
    refine ⟨⟨_,_,q.prf⟩,?_⟩
    rw [coefsM,calls_bind,calls_pure,List.append_nil]
    change (calls h (TreeLeaf.queries seed g)).Sublist
      (calls h (Riscv.execute Signer.image (TreeLeaf.groupCost g).steps s))
    rw [eq]
  have b := from_answers_calls q.entry q.bound (h := h) (t := t) ⟨_,_,q.leaves⟩
  rw [batch,Signer.HT3Coeff.ideal]
  exact a.trans b
end
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.FieldTree
open Alias29.Images.Tree (seed128)
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
open Uniform2752.Asked (calls calls_bind calls_pure)
variable {g j n : Nat} {s t : MachineState} {h : Hash} {sk : SecretKey}

theorem rest_calls (sk : SecretKey) (h : Hash) (co : List Nat) (r : Nat)
    (pos : 0 < j) (endAt : j+n ≤ 12) :
    calls h (Top.walk sk (n+r) (12*g+j) co) =
      portion h g co j n ++ calls h (Top.walk sk r (12*g+(j+n)) co) := by
  induction n generalizing j with
  | zero => rw [Nat.zero_add,Nat.add_zero,portion,List.nil_append]
  | succ n ih =>
    have off : (12*g+j) % 12 ≠ 0 := by omega
    rw [Nat.succ_add,Top.walk,Top.refresh,if_neg off]
    simp only [calls_bind,calls_pure,evalWithAnswerFn_pure,List.nil_append,List.append_nil]
    rw [Nat.add_assoc (12*g) j 1,ih (j := j+1) (by omega) (by omega),portion,
      List.append_assoc,show j+1+n=j+(n+1) by omega]

theorem group_walk (sk : SecretKey) (h : Hash) (co : List Nat) (r : Nat)
    (hg : g < 35) :
    calls h (Top.walk sk (LeafMark.size g+r) (12*g) co) =
      batch h (seed128 sk) g ++ calls h (Top.walk sk r (12*g+LeafMark.size g)
        (evalWithAnswerFn h (coefsM (seed128 sk) 3 0 g))) := by
  have pos : 0 < LeafMark.size g := by unfold LeafMark.size; omega
  have bound : LeafMark.size g ≤ 12 := by unfold LeafMark.size; omega
  generalize e : LeafMark.size g = m at pos bound ⊢
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.succ_add,Top.walk,Top.refresh,if_pos (by omega),show 12*g/12 = g by omega]
    simp only [calls_bind,calls_pure,List.append_nil]
    rw [rest_calls (g := g) (j := 1) (n := m) sk h _ r (by decide) (by omega),
      batch,e,portion,Nat.add_zero,show 1+m = m+1 by omega,List.append_assoc,List.append_assoc]

theorem groups_calls (path : LeafAll.Groups .sign h (seed128 sk) g s t)
    (co : List Nat) :
    Part h s t (Fold.total (LeafAll.partSteps .sign) g (35-g))
      (calls h (Top.walk sk (412-12*g) (12*g) co)) := by
  induction path generalizing co with
  | last q =>
    rw [show 412-12*34 = LeafMark.size 34 + 0 by decide,group_walk sk h co 0 (by decide),
      Top.walk,calls_pure,List.append_nil]
    change Part h _ _ (Fold.total (LeafAll.partSteps .sign) 34 1) _
    rw [Fold.total,Fold.total,Nat.add_zero]
    exact batch_calls q
  | @next g s u v t hg q _ ih =>
    have sz : LeafMark.size g = 12 := by unfold LeafMark.size; omega
    rw [show 412-12*g = LeafMark.size g+(412-12*(g+1)) by omega,
      group_walk sk h co _ (by omega),show 12*g+LeafMark.size g = 12*(g+1) by omega,
      show 35-g = 35-(g+1)+1 by omega,Fold.total]
    exact (batch_calls q).trans (ih _)

theorem leaf_trace (r : LeafMark.Runs .sign h s t (LeafAll.treeSteps .sign)
      (LeafAll.treeCycles .sign) 380723)
    (out : LeafAll.Returned .sign h (seed128 sk) s t) :
    actual h s (LeafAll.treeSteps .sign) = calls h (Top.leaves sk) := by
  obtain ⟨u,setup,path⟩ := out.trace
  have part := Part.before (Retained.ordinary setup) (groups_calls (sk := sk) path [])
  rw [show 35-0 = 35 by rfl,(LeafAll.tree_prices .sign).1] at part
  exact exact_leaves r part
end
#print axioms rest_calls
#print axioms group_walk
#print axioms groups_calls
#print axioms leaf_trace
end Alias29.U2752.SignerLog.LeafSeek
