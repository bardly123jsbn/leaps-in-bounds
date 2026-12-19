import LeapsInBounds.Proofs.Ramsey715.Core
import LeapsInBounds.Proofs.Ramsey715.Graph
import LeapsInBounds.Proofs.Ramsey715.Rows

set_option maxRecDepth 200000
set_option maxHeartbeats 60000000

namespace LeapsInBounds.Proofs.Ramsey715.Bridge2
open LeapsInBounds.Proofs.Ramsey715.Core LeapsInBounds.Proofs.Ramsey715.Graph LeapsInBounds.Proofs.Ramsey715.Rows

theorem rowR10_ok_4 : checkRowsR10 4 0 61 = true := by rfl
theorem rowR10_ok_5 : checkRowsR10 5 0 61 = true := by rfl

end LeapsInBounds.Proofs.Ramsey715.Bridge2
