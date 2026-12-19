module

public import LeapsInBounds.Proofs.BookRamseyB3.Scalar31

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyB3.At31
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

theorem checkSmall : check small = true := by decide +kernel
theorem checkLarge : check large = true := by decide +kernel
end LeapsInBounds.Proofs.BookRamseyB3.At31
