module

public import LeapsInBounds.Proofs.BookRamseyB3.Scalar33

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyB3.At33
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

theorem checkPlus : check (outer 2) = true := by decide +kernel
theorem checkMinus : check (outer (-1)) = true := by decide +kernel
theorem checkMiddle : check middle = true := by decide +kernel
end LeapsInBounds.Proofs.BookRamseyB3.At33
