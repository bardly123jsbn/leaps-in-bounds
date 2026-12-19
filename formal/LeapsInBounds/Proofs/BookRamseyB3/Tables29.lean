module

public import LeapsInBounds.Proofs.BookRamseyB3.Words29

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyB3.At29
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem tab3 : legal 3 =
    [1,2,4] := by decide +kernel

theorem tab4 : legal 4 =
    [1,2,3,4,5,6,8,9,10,12] := by decide +kernel

theorem tab5 : legal 5 =
    [3,5,6,9,10,12,17,18,20,24] := by decide +kernel

theorem tab6 : legal 6 =
    [5,9,10,17,18,20,21,34,36,40,42] := by decide +kernel

theorem tab7 : legal 7 =
    [9,17,18,19,21,25,34,36,37,38,41,42,50,68,72,73,74,76,82,84,100] := by decide +kernel

theorem tab8 : legal 8 =
    [17,19,21,25,34,35,37,38,41,42,49,50,51,68,69,70,73,74,76,81,82,84,85,98,100,102,136,137,138,140,145,146,148,152,153,162,164,168,170,196,200,204] := by decide +kernel

theorem tab9 : legal 9 =
    [35,37,41,49,51,69,70,73,74,81,82,83,85,98,99,101,102,137,138,140,145,146,148,149,153,162,164,165,166,169,170,196,198,202,204,273,274,276,280,281,290,292,296,297,298,305,306,324,328,330,332,338,340,392,396,404,408] := by decide +kernel

theorem tab10 : legal 10 =
    [69,73,81,83,85,99,101,137,138,145,146,147,149,153,162,163,165,166,169,170,197,198,201,202,273,274,276,277,281,290,292,293,294,297,298,305,306,324,325,326,329,330,332,337,338,340,341,394,396,402,404,546,548,552,553,554,561,562,580,584,585,586,588,593,594,596,610,612,648,650,652,658,660,664,674,676,680,682,788,792,804,808] := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyB3.At29
