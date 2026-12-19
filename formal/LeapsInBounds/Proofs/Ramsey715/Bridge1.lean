import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Graph
import LeapsInBounds.Proofs.Ramsey715.Rows

set_option maxRecDepth 200000
set_option maxHeartbeats 60000000

namespace LeapsInBounds.Proofs.Ramsey715.Bridge1
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Graph LeapsInBounds.Proofs.Ramsey715.Rows

theorem rowR10_ok_2 : checkRowsR10 2 0 61 = true := by rfl
theorem rowR10_ok_3 : checkRowsR10 3 0 61 = true := by rfl

end LeapsInBounds.Proofs.Ramsey715.Bridge1
