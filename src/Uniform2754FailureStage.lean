/-! The signing loop records a failure stage without importing
the census of failure histories. -/

namespace Uniform2754.Calls.Digest

inductive Stage where
  | owner | first | second | third
  deriving DecidableEq

end Uniform2754.Calls.Digest
