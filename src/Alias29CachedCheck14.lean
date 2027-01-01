import Alias29CachedDefs
namespace Alias29.FastRows
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
private theorem qLLLL : tab336.left.left.left.left.validB = true := by decide +kernel
private theorem qLLLR : tab336.left.left.left.right.validB = true := by decide +kernel
private theorem qLLRL : tab336.left.left.right.left.validB = true := by decide +kernel
private theorem qLLRR : tab336.left.left.right.right.validB = true := by decide +kernel
private theorem qLRLL : tab336.left.right.left.left.validB = true := by decide +kernel
private theorem qLRLR : tab336.left.right.left.right.validB = true := by decide +kernel
private theorem qLRRL : tab336.left.right.right.left.validB = true := by decide +kernel
private theorem qLRRR : tab336.left.right.right.right.validB = true := by decide +kernel
private theorem qRLLL : tab336.right.left.left.left.validB = true := by decide +kernel
private theorem qRLLR : tab336.right.left.left.right.validB = true := by decide +kernel
private theorem qRLRL : tab336.right.left.right.left.validB = true := by decide +kernel
private theorem qRLRR : tab336.right.left.right.right.validB = true := by decide +kernel
private theorem qRRLL : tab336.right.right.left.left.validB = true := by decide +kernel
private theorem qRRLR : tab336.right.right.left.right.validB = true := by decide +kernel
private theorem qRRRL : tab336.right.right.right.left.validB = true := by decide +kernel
private theorem qRRRR : tab336.right.right.right.right.validB = true := by decide +kernel
theorem tab336ok : tab336.valid := (Cache.valid_of_halves (Cache.valid_of_halves (Cache.valid_of_halves (Cache.valid_of_halves (Cache.valid_of_validB qLLLL) (Cache.valid_of_validB qLLLR)) (Cache.valid_of_halves (Cache.valid_of_validB qLLRL) (Cache.valid_of_validB qLLRR))) (Cache.valid_of_halves (Cache.valid_of_halves (Cache.valid_of_validB qLRLL) (Cache.valid_of_validB qLRLR)) (Cache.valid_of_halves (Cache.valid_of_validB qLRRL) (Cache.valid_of_validB qLRRR)))) (Cache.valid_of_halves (Cache.valid_of_halves (Cache.valid_of_halves (Cache.valid_of_validB qRLLL) (Cache.valid_of_validB qRLLR)) (Cache.valid_of_halves (Cache.valid_of_validB qRLRL) (Cache.valid_of_validB qRLRR))) (Cache.valid_of_halves (Cache.valid_of_halves (Cache.valid_of_validB qRRLL) (Cache.valid_of_validB qRRLR)) (Cache.valid_of_halves (Cache.valid_of_validB qRRRL) (Cache.valid_of_validB qRRRR)))))
#print axioms tab336ok
#print axioms qLLLL
#print axioms qLLLR
#print axioms qLLRL
#print axioms qLLRR
#print axioms qLRLL
#print axioms qLRLR
#print axioms qLRRL
#print axioms qLRRR
#print axioms qRLLL
#print axioms qRLLR
#print axioms qRLRL
#print axioms qRLRR
#print axioms qRRLL
#print axioms qRRLR
#print axioms qRRRL
#print axioms qRRRR
end Alias29.FastRows
