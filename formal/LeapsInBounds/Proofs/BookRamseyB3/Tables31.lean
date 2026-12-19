module

public import LeapsInBounds.Proofs.BookRamseyB3.Words31

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyB3.At31
set_option maxRecDepth 12000
set_option maxHeartbeats 32000000

/-! Legal masks, from least significant to most significant bit along the cycle. -/
theorem tab3 : legal 3 =
    [1,2,4] := by decide +kernel

theorem tab4 : legal 4 =
    [3,5,6,9,10,12] := by decide +kernel

theorem tab5 : legal 5 =
    [5,9,10,18,20] := by decide +kernel

theorem tab6 : legal 6 =
    [9,18,21,36,42] := by decide +kernel

theorem tab7 : legal 7 =
    [19,21,25,37,38,41,42,50,73,74,76,82,84,100] := by decide +kernel

theorem tab8 : legal 8 =
    [37,41,51,73,74,82,85,102,146,148,153,164,170,204] := by decide +kernel

theorem tab9 : legal 9 =
    [73,83,85,101,146,149,153,165,166,169,170,202,292,297,298,306,
     330,332,338,340,404] := by decide +kernel

theorem tab10 : legal 10 =
    [147,149,153,165,169,201,293,294,297,298,306,329,330,338,341,402,
     585,586,588,594,596,612,658,660,676,682,804] := by decide +kernel

theorem tab11 : legal 11 =
    [293,297,307,329,339,341,403,405,409,585,586,594,597,613,614,658,
     661,665,677,678,681,682,806,810,818,1170,1172,1177,1188,1193,1194,1225,
     1226,1228,1316,1322,1330,1354,1356,1362,1364,1612,1620,1636] := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyB3.At31
