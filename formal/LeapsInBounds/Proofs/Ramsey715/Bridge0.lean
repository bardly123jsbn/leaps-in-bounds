import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Graph
import LeapsInBounds.Proofs.Ramsey715.Rows

set_option maxRecDepth 200000
set_option maxHeartbeats 60000000

namespace LeapsInBounds.Proofs.Ramsey715.Bridge0
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Graph LeapsInBounds.Proofs.Ramsey715.Rows

theorem rowR10_ok_0 : checkRowsR10 0 0 61 = true := by rfl
theorem rowR10_ok_1 : checkRowsR10 1 0 61 = true := by rfl

end LeapsInBounds.Proofs.Ramsey715.Bridge0
