import HT3CoeffGroup

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
namespace Alias29.U2752.Signer.HT3Coeff
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
open LeafAll (digits)
section
open LeafAll (Groups Returned AtPorts)
variable {s t : MachineState} {g k f : Nat} {h : Hash} {seed : BitVec 128}
    {ra sp : Word}

theorem Kept.groups (path : Groups .sign h seed g s t) (hg : g ≤ 34) :
    Kept s t (12*g) := by
  refine ⟨(Retained.groups (n := 34-g) path (by omega)).keep,?_⟩
  intro p lo hi
  apply path.frame
  unfold LeafAll.OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
    LeafAll.OutsideLoop Outside
  exact ⟨⟨by omega,by omega⟩,⟨⟨by omega,fun _ => ⟨by omega,by omega⟩⟩,by omega⟩,
    by omega,by omega⟩

theorem groups (path : Groups .sign h seed g s t) (lo : g ≤ k) (hk : k < 35) :
    Outputs h t k 0 (number h seed k) := by
  induction path with
  | last q =>
    have : k = 34 := by omega
    subst k
    exact from_part q
  | @next g s u v t hg q rest ih =>
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · subst k
      intro j _ hj
      have out := from_part q j (Nat.zero_le _) hj
      apply out.keep (Kept.groups rest (by omega))
      · unfold LeafMark.size at hj
        omega
      · omega
    · exact ih lt

def idealLeaf (h : Hash) (seed : BitVec 128) (f : Nat) : Top.Leaf :=
  evalWithAnswerFn h (Top.leafMarks f (coefsOf (digits (f/12)) (number h seed (f/12))))

theorem returned (q : Returned .sign h seed s t) (hf : f < 412) :
    Output t f (idealLeaf h seed f) := by
  obtain ⟨_,_,path⟩ := q.trace
  have out := groups path (k := f/12) (Nat.zero_le _) (by omega) (f%12) (Nat.zero_le _)
    (by unfold LeafMark.size; omega)
  unfold HT3Marks.value at out
  rw [show 12*(f/12)+f%12 = f by omega] at out
  exact out

theorem Kept.ports {pc : Word} (p : TopCall.Ports pc s t) : Kept s t 412 := by
  have keep : Retained.Kept s t := by
    apply Retained.Kept.of_frame
    intro z hz
    have far := hz.1
    apply p.frame <;> rintro rfl <;> exact absurd far (by decide)
  refine ⟨keep,?_⟩
  intro a lo hi
  apply p.frame
  · rintro rfl
    exact absurd hi (by decide)
  · rintro rfl
    exact absurd lo (by decide)

theorem at_ports (q : AtPorts .sign h seed ra sp t) (hf : f < 412) :
    Output t f (idealLeaf h seed f) := by
  obtain ⟨_,_,done,p⟩ := q.trace
  exact (returned done hf).keep (Kept.ports p) hf le_rfl
end
section
open Alias29.Images.Tree (seed128)
open Uniform2752.Visit.HT3 (OpenScan Opened open3 open3_index)
variable {i n f : Nat} {sk : SecretKey} {h : Hash} {co : List Nat}

def coefs (h : Hash) (sk : SecretKey) (g : Nat) :=
  coefsOf (digits g) (number h (seed128 sk) g)

private theorem refresh (prev : i % 12 ≠ 0 → co = coefs h sk (i/12)) :
    evalWithAnswerFn h (Top.refresh sk i co) = coefs h sk (i/12) := by
  unfold Top.refresh
  split
  · exact ideal _ _ _
  · rename_i notFirst
    exact prev notFirst

private theorem walk (lo : i ≤ f) (hi : f < i+n)
    (prev : i % 12 ≠ 0 → co = coefs h sk (i/12)) :
    (evalWithAnswerFn h (Top.walk sk n i co)).getD (f-i) [] = idealLeaf h (seed128 sk) f := by
  induction n generalizing i co with
  | zero => omega
  | succ n ih =>
    rw [Top.walk,evalWithAnswerFn_bind,refresh prev,evalWithAnswerFn_bind,
      evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · subst f
      rw [Nat.sub_self,List.getD_cons_zero]
      rfl
    · rw [show f-i = f-(i+1)+1 by omega,List.getD_cons_succ]
      apply ih lt (by omega)
      intro next
      rw [show (i+1)/12 = i/12 by omega]

theorem leaf_eq (h : Hash) (sk : SecretKey) (hf : f < 412) :
    (evalWithAnswerFn h (Top.leaves sk)).getD f [] = idealLeaf h (seed128 sk) f :=
  walk (i := 0) (n := 412) (co := []) (Nat.zero_le f) hf (by simp)

theorem opened_eq {S : OpenScan} {a : Top.Top2752 S.toScan}
    {p : Uniform2752.Digest.Place} {o : Opened}
    (cache : evalWithAnswerFn h (Top.cached S.toScan sk) = some a)
    (opened : open3 S a p = some o) :
    o.leaf = idealLeaf h (seed128 sk) o.index := by
  obtain ⟨eq,lt,leaf⟩ := open3_index _ _ _ opened
  rw [leaf,← eq,(Top.cached_leaves S.toScan sk h cache).1]
  exact leaf_eq _ _ lt
end
#print axioms leaf_eq
#print axioms opened_eq
end Alias29.U2752.Signer.HT3Coeff
