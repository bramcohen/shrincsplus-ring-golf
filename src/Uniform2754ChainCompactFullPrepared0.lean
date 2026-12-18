import Uniform2754ChainCompactFullPrepared
import Uniform2754ChainCompactRows
namespace Uniform2754.ChainCompact.Full.Prepared.S0
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 210000
def r100 : List Item := (eval% make Page.Rows.blob 0 1 0 0)
theorem r100Eq : r100 = make Page.Rows.blob 0 1 0 0 := beq_iff_eq.mp (by decide +kernel)
def r200 : List Item := (eval% make Page.Rows.blob 0 2 0 0)
theorem r200Eq : r200 = make Page.Rows.blob 0 2 0 0 := beq_iff_eq.mp (by decide +kernel)
def r300 : List Item := (eval% make Page.Rows.blob 0 3 0 0)
theorem r300Eq : r300 = make Page.Rows.blob 0 3 0 0 := beq_iff_eq.mp (by decide +kernel)
def r400 : List Item := (eval% make Page.Rows.blob 0 4 0 0)
theorem r400Eq : r400 = make Page.Rows.blob 0 4 0 0 := beq_iff_eq.mp (by decide +kernel)
def r500 : List Item := (eval% make Page.Rows.blob 0 5 0 0)
theorem r500Eq : r500 = make Page.Rows.blob 0 5 0 0 := beq_iff_eq.mp (by decide +kernel)
def r600 : List Item := (eval% make Page.Rows.blob 0 6 0 0)
theorem r600Eq : r600 = make Page.Rows.blob 0 6 0 0 := beq_iff_eq.mp (by decide +kernel)
def r700 : List Item := (eval% make Page.Rows.blob 0 7 0 0)
theorem r700Eq : r700 = make Page.Rows.blob 0 7 0 0 := beq_iff_eq.mp (by decide +kernel)
def r800 : List Item := (eval% make Page.Rows.blob 0 8 0 0)
theorem r800Eq : r800 = make Page.Rows.blob 0 8 0 0 := beq_iff_eq.mp (by decide +kernel)
def row (k r m : ℕ) : {w : List Item // w = make Page.Rows.blob 0 k r m} :=
  match k,r,m with
  | 1,0,0 => ⟨r100,r100Eq⟩
  | 2,0,0 => ⟨r200,r200Eq⟩
  | 3,0,0 => ⟨r300,r300Eq⟩
  | 4,0,0 => ⟨r400,r400Eq⟩
  | 5,0,0 => ⟨r500,r500Eq⟩
  | 6,0,0 => ⟨r600,r600Eq⟩
  | 7,0,0 => ⟨r700,r700Eq⟩
  | 8,0,0 => ⟨r800,r800Eq⟩
  | _,_,_ => ⟨_,rfl⟩
end Uniform2754.ChainCompact.Full.Prepared.S0
