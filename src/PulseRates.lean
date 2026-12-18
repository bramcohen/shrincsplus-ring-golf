import PulseModel
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

variable (seven : Bool) (t : Fin 14) (u : Vec) (b : Signs)
def symbolGrant (a : Symbol) := emit t a.1 a.2
def symbolFlag (a : Symbol) := outFlag t a.1

def rolePair (r : Role) : Rate :=
  (cdf (symbolGrant t) (fun a => if ¬symbolFlag t a then chargeSymbol seven t r a else 0) u b,
   cdf (symbolGrant t) (fun a => if symbolFlag t a then chargeSymbol seven t r a else 0) u b)

def rolePolynomial (q k r : ℕ) :=
  List.replicate k (rolePair seven t u b .present) ++
  List.replicate r (rolePair seven t u b .start) ++
  List.replicate (q-k-r) (rolePair seven t u b .idle)

def rowCDF (q k r n : ℕ) (v : Vec) (s : Signs) :=
  if test v s 0 then poly (rolePolynomial seven t v s q k r) n else 0

variable {q : ℕ} (I M : Finset (Fin q))
theorem roleCount (d : Disjoint I M) (n : ℕ) :
    poly ((univ : Finset (Fin q)).toList.map
      (fun j => rolePair seven t u b (role I M j))) n =
    poly (rolePolynomial seven t u b q I.card M.card) n := by
  let f := fun j => rolePair seven t u b (role I M j)
  let D := (I ∪ M)ᶜ
  have nd : (I.toList++M.toList++D.toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,?_⟩,nodup_toList _,?_⟩
    · intro j ha k hb eq; subst k
      exact disjoint_left.mp d (mem_toList.mp ha) (mem_toList.mp hb)
    · intro j ha k hc eq; subst k
      exact (mem_compl.mp (mem_toList.mp hc))
        (mem_union.mpr ((List.mem_append.mp ha).imp mem_toList.mp mem_toList.mp))
  have ra (j) (a : j∈I.toList) : f j=rolePair seven t u b .present := by
    unfold f role;rw [if_pos (mem_toList.mp a)]
  have rb (j) (a : j∈M.toList) : f j=rolePair seven t u b .start := by
    unfold f role;rw [if_neg (disjoint_left.mp d.symm (mem_toList.mp a)),if_pos (mem_toList.mp a)]
  have rc (j) (a : j∈D.toList) : f j=rolePair seven t u b .idle := by
    have z := mem_compl.mp (mem_toList.mp a)
    unfold f role
    rw [if_neg (fun m => z (mem_union_left _ m)),if_neg (fun m => z (mem_union_right _ m))]
  have p := countCoef f _ nd n
  simp only [List.toFinset_append,toList_toFinset,List.map_append,repeatRate f _ _ ra,
    repeatRate f _ _ rb,repeatRate f _ _ rc,length_toList] at p
  have e : D.card=q-I.card-M.card := by
    rw [show D=(I∪M)ᶜ from rfl,card_compl,Fintype.card_fin,card_union_of_disjoint d]
    omega
  rw [e,show I∪M∪D=univ from union_compl _] at p
  rw [←countCoef _ _ (nodup_toList _),toList_toFinset]
  exact p

theorem countThreshold (d : Disjoint I M) (n : ℕ) :
    threshold (A:=fun _ : Fin q => Symbol) (fun _ => symbolGrant t)
      (fun j => chargeSymbol seven t (role I M j)) (fun _ => symbolFlag t) n =
      rowCDF seven t q I.card M.card n := by
  funext v s
  rw [threshold,rowCDF,←roleCount seven t v s I M d]
  rfl

#print axioms countThreshold
end
end Short2755.Primary.Trio.Track.Block
