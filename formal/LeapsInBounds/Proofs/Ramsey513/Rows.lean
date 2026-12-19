import LeapsInBounds.Proofs.Ramsey513.Core
import LeapsInBounds.Proofs.Ramsey513.Graph

/-!
# Ramsey513.Rows — 4×60-Bit Adjacency Tables (`rowR4`, `rowB4`), Bridge, & Orbit Masks

Stores the 240 red adjacency rows of `adj240` as four depth-6 binary lookup trees of 60
unboxed `M4` masks (`rowR4`), defines blue adjacency `rowB4` by bitwise complement `compM4`,
proves exact equivalence with algebraic `adj240Nat` purely inside the Lean 4 kernel (`by rfl`),
and defines the 6 red and 8 blue orbit masks plus the two peel lists splitting blue orbit 1.

Zero Mathlib, zero `sorry`, zero `native_decide`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 1024

namespace LeapsInBounds.Proofs.Ramsey513

private def rowR4_0 (b : Nat) : M4 :=
  (Bool.casesOn (Nat.ble b 29) (Bool.casesOn (Nat.ble b 44) (Bool.casesOn (Nat.ble b 52) (Bool.casesOn (Nat.ble b 56) (Bool.casesOn (Nat.ble b 58) ⟨0x40ab66104242086,0x4651e1e298b6a81,0x606920480358024,0x3015e23d4044960⟩ (Bool.casesOn (Nat.ble b 57) ⟨0xa055b3082121043,0x2328f0f14c1b540,0x3034922401ac012,0x280af11ea0224b0⟩ ⟨0x502ad9841090821,0x11947878a64daa0,0x181a491200d6009,0x2405788f5011258⟩)) (Bool.casesOn (Nat.ble b 54) (Bool.casesOn (Nat.ble b 55) ⟨0x28156cc20848410,0x88ca3c3c5366d50,0xc0d2489006b004,0x2202bc47a80892c⟩ ⟨0x140ab6610424208,0x44651e1e29b36a8,0x60690448035802,0x31015e23d404496⟩) (Bool.casesOn (Nat.ble b 53) ⟨0xa055b308212104,0x22328f0f1499b54,0x3034a22401ac01,0x2880af11ea0224b⟩ ⟨0x502ad984109082,0x911947878a0cdaa,0x8181a711200d600,0x24405788f501125⟩))) (Bool.casesOn (Nat.ble b 48) (Bool.casesOn (Nat.ble b 50) (Bool.casesOn (Nat.ble b 51) ⟨0x28156cc2084841,0x488ca3c3c5066d5,0xc0c0d1889006b00,0x32202bc47a80892⟩ ⟨0x8140ab661042420,0x244651e1e2c336a,0x606068c44803580,0x291015e23d40449⟩) (Bool.casesOn (Nat.ble b 49) ⟨0x40a055b30821210,0x122328f0f1219b5,0xb03036622401ac0,0x24880af11ea0224⟩ ⟨0xa0502ad98410908,0x91194787890cda,0x581819311200d60,0x324405788f50112⟩)) (Bool.casesOn (Nat.ble b 46) (Bool.casesOn (Nat.ble b 47) ⟨0x5028156cc208484,0x488ca3c3c0866d,0x2c0c0e9889006b0,0x292202bc47a8089⟩ ⟨0xa8140ab66104242,0x244651e1e04336,0x9606054c4480358,0x3491015e23d4044⟩) (Bool.casesOn (Nat.ble b 45) ⟨0x540a055b3082121,0x122328f0f0219b,0x4b0300a622401ac,0x3a4880af11ea022⟩ ⟨0xaa0502ad9841090,0x91194787c10cd,0x2581805311200d6,0x2d24405788f5011⟩)))) (Bool.casesOn (Nat.ble b 37) (Bool.casesOn (Nat.ble b 41) (Bool.casesOn (Nat.ble b 43) ⟨0xd5028156cc20848,0x488ca3c3a0866,0x92c0c229889006b,0x2692202bc47a808⟩ (Bool.casesOn (Nat.ble b 42) ⟨0x6a8140ab6610424,0x80244651e190433,0x49606314c448035,0x23491015e23d404⟩ ⟨0xb540a055b308212,0xc0122328f088219,0x24b0338a622401a,0x21a4880af11ea02⟩)) (Bool.casesOn (Nat.ble b 39) (Bool.casesOn (Nat.ble b 40) ⟨0xdaa0502ad984109,0x60091194780410c,0x12581bc5311200d,0x20d24405788f501⟩ ⟨0x6d5028156cc2084,0xb00488ca3c42086,0x892c0de29889006,0x20692202bc47a80⟩) (Bool.casesOn (Nat.ble b 38) ⟨0x36a8140ab661042,0x580244651e21043,0x449604f14c44803,0x303491015e23d40⟩ ⟨0x9b540a055b30821,0xac0122328f10821,0x224b0078a622401,0x381a4880af11ea0⟩))) (Bool.casesOn (Nat.ble b 33) (Bool.casesOn (Nat.ble b 35) (Bool.casesOn (Nat.ble b 36) ⟨0xcdaa0502ad98410,0xd600911947c8410,0x1125803c5311200,0x2c0d24405788f50⟩ ⟨0x66d5028156cc208,0x6b00488ca3a4208,0x892c21e2988900,0x260692202bc47a8⟩) (Bool.casesOn (Nat.ble b 34) ⟨0x336a8140ab66104,0x358024465192104,0x449630f14c4480,0x2303491015e23d4⟩ ⟨0x19b540a055b3082,0x1ac012232889082,0x224b3878a62240,0x2181a4880af11ea⟩)) (Bool.casesOn (Nat.ble b 31) (Bool.casesOn (Nat.ble b 32) ⟨0xcdaa0502ad9841,0xd6009119404841,0x1125bc3c531120,0x20c0d24405788f5⟩ ⟨0x866d5028156cc20,0x6b00488ca42420,0x80892de1e298890,0x2060692202bc47a⟩) (Bool.casesOn (Nat.ble b 30) ⟨0x4336a8140ab6610,0x35802446521210,0x404494f0f14c448,0x30303491015e23d⟩ ⟨0x219b540a055b308,0x1ac01223290908,0xa022487878a6224,0x38181a4880af11e⟩))))) (Bool.casesOn (Nat.ble b 14) (Bool.casesOn (Nat.ble b 22) (Bool.casesOn (Nat.ble b 26) (Bool.casesOn (Nat.ble b 28) ⟨0x10cdaa0502ad984,0xd600911908484,0x5011263c3c53112,0x2c0c0d24405788f⟩ (Bool.casesOn (Nat.ble b 27) ⟨0x866d5028156cc2,0x6b00488c84242,0xa808911e1e29889,0x36060692202bc47⟩ ⟨0x4336a8140ab661,0x803580244602121,0xd4044a8f0f14c44,0x2b0303491015e23⟩)) (Bool.casesOn (Nat.ble b 24) (Bool.casesOn (Nat.ble b 25) ⟨0x8219b540a055b30,0x401ac0122341090,0xea022547878a622,0x258181a4880af11⟩ ⟨0x410cdaa0502ad98,0x200d600911a0848,0xf50110a3c3c5311,0x32c0c0d24405788⟩) (Bool.casesOn (Nat.ble b 23) ⟨0x20866d5028156cc,0x9006b0048890424,0x7a808a51e1e2988,0x296060692202bc4⟩ ⟨0x104336a8140ab66,0x480358024408212,0x3d404728f0f14c4,0x24b0303491015e2⟩))) (Bool.casesOn (Nat.ble b 18) (Bool.casesOn (Nat.ble b 20) (Bool.casesOn (Nat.ble b 21) ⟨0x8219b540a055b3,0x2401ac012204109,0x1ea021947878a62,0x3258181a4880af1⟩ ⟨0x8410cdaa0502ad9,0x1200d6009142084,0x8f5010ca3c3c531,0x292c0c0d2440578⟩) (Bool.casesOn (Nat.ble b 19) ⟨0x420866d5028156c,0x89006b0048e1042,0x47a808651e1e298,0x2496060692202bc⟩ ⟨0x2104336a8140ab6,0x448035802430821,0x23d406328f0f14c,0x224b0303491015e⟩)) (Bool.casesOn (Nat.ble b 16) (Bool.casesOn (Nat.ble b 17) ⟨0x908219b540a055b,0x22401ac01218410,0x11ea011947878a6,0x31258181a4880af⟩ ⟨0x48410cdaa0502ad,0x11200d60094c208,0x88f5008ca3c3c53,0x2892c0c0d244057⟩) (Bool.casesOn (Nat.ble b 15) ⟨0x2420866d5028156,0x889006b004e6104,0xc47a804651e1e29,0x24496060692202b⟩ ⟨0x12104336a8140ab,0xc44803580233082,0xe23d422328f0f14,0x2224b0303491015⟩)))) (Bool.casesOn (Nat.ble b 7) (Bool.casesOn (Nat.ble b 11) (Bool.casesOn (Nat.ble b 13) ⟨0x908219b540a055,0x622401ac0159841,0xf11ea111947878a,0x211258181a4880a⟩ (Bool.casesOn (Nat.ble b 12) ⟨0x848410cdaa0502a,0x311200d600ecc20,0x788f5088ca3c3c5,0x20892c0c0d24405⟩ ⟨0x42420866d502815,0x9889006b0036610,0xbc47aa44651e1e2,0x204496060692202⟩)) (Bool.casesOn (Nat.ble b 9) (Bool.casesOn (Nat.ble b 10) ⟨0x212104336a8140a,0x4c448035805b308,0x5e23d522328f0f1,0x20224b030349101⟩ ⟨0x10908219b540a05,0xa622401ac02d984,0xaf11e8911947878,0x3011258181a4880⟩) (Bool.casesOn (Nat.ble b 8) ⟨0x848410cdaa0502,0x5311200d6056cc2,0x5788f4488ca3c3c,0x280892c0c0d2440⟩ ⟨0x42420866d50281,0x29889006b02b661,0x2bc478244651e1e,0x340449606069220⟩))) (Bool.casesOn (Nat.ble b 3) (Bool.casesOn (Nat.ble b 5) (Bool.casesOn (Nat.ble b 6) ⟨0x8212104336a8140,0x14c448035855b30,0x15e23c122328f0f,0x2a0224b03034910⟩ ⟨0x410908219b540a0,0x8a622401ac2ad98,0xaf11c091194787,0x35011258181a488⟩) (Bool.casesOn (Nat.ble b 4) ⟨0x20848410cdaa050,0xc5311200d6156cc,0x5788c0488ca3c3,0x3a80892c0c0d244⟩ ⟨0x1042420866d5028,0xe29889006b0ab66,0x2bc440244651e1,0x3d4044960606922⟩)) (Bool.casesOn (Nat.ble b 1) (Bool.casesOn (Nat.ble b 2) ⟨0x8212104336a814,0xf14c448035855b3,0x15e200122328f0,0x3ea0224b0303491⟩ ⟨0x8410908219b540a,0x78a622401a82ad9,0x80af12009119478,0x2f5011258181a48⟩) (Bool.casesOn (Nat.ble b 0) ⟨0xc20848410cdaa05,0x3c5311200d0156c,0x40578b00488ca3c,0x27a80892c0c0d24⟩ ⟨0x61042420866d502,0x1e29889006c0ab6,0x202bc580244651e,0x23d404496060692⟩))))))

private def rowR4_1 (b : Nat) : M4 :=
  (Bool.casesOn (Nat.ble b 29) (Bool.casesOn (Nat.ble b 44) (Bool.casesOn (Nat.ble b 52) (Bool.casesOn (Nat.ble b 56) (Bool.casesOn (Nat.ble b 58) ⟨0x1200d6009119478,0xf50112581bc531,0x3082100d2440578,0x508219b540e055b⟩ (Bool.casesOn (Nat.ble b 57) ⟨0x89006b00488ca3c,0x7a80892c09e298,0x98410a0692202bc,0x48410cdaa0702ad⟩ ⟨0x44803580244651e,0x3d40449600f14c,0xcc208703491015e,0x4420866d5038156⟩)) (Bool.casesOn (Nat.ble b 54) (Bool.casesOn (Nat.ble b 55) ⟨0x22401ac0122328f,0x1ea0224b0078a6,0x66104181a4880af,0x52104336a81c0ab⟩ ⟨0x11200d600911947,0x80f501125843c53,0xb30820c0d244057,0x4908219b540e055⟩) (Bool.casesOn (Nat.ble b 53) ⟨0x889006b00488ca3,0xc07a80892c61e29,0xd9841060692202b,0x448410cdaa0702a⟩ ⟨0xc44803580244651,0xe03d40449670f14,0x6cc208303491015,0x42420866d503815⟩))) (Bool.casesOn (Nat.ble b 48) (Bool.casesOn (Nat.ble b 50) (Bool.casesOn (Nat.ble b 51) ⟨0x622401ac0122328,0xf01ea0224b7878a,0xb66104181a4880a,0x412104336a81c0a⟩ ⟨0x311200d60091194,0x780f501125bc3c5,0x5b30800c0d24405,0x50908219b540e05⟩) (Bool.casesOn (Nat.ble b 49) ⟨0x9889006b00488ca,0xbc07a808929e1e2,0xad9842060692202,0x4848410cdaa0702⟩ ⟨0x4c4480358024465,0x5e03d404490f0f1,0x56cc23030349101,0x442420866d50381⟩)) (Bool.casesOn (Nat.ble b 46) (Bool.casesOn (Nat.ble b 47) ⟨0xa622401ac012232,0xaf01ea0224c7878,0xab66118181a4880,0x4212104336a81c0⟩ ⟨0x5311200d6009119,0x5780f5011223c3c,0x55b30ac0c0d2440,0x410908219b540e0⟩) (Bool.casesOn (Nat.ble b 45) ⟨0x29889006b00488c,0x2bc07a808951e1e,0x2ad985606069220,0x40848410cdaa070⟩ ⟨0x14c448035802446,0x15e03d4044a8f0f,0x156cc0b03034910,0x5042420866d5038⟩)))) (Bool.casesOn (Nat.ble b 37) (Bool.casesOn (Nat.ble b 41) (Bool.casesOn (Nat.ble b 43) ⟨0x8a622401ac01223,0xaf01ea02214787,0xab66258181a488,0x48212104336a81c⟩ (Bool.casesOn (Nat.ble b 42) ⟨0xc5311200d600911,0x5780f50114a3c3,0x55b312c0c0d244,0x4410908219b540e⟩ ⟨0xe29889006b00488,0x2bc07a808e51e1,0x2ad98960606922,0x420848410cdaa07⟩)) (Bool.casesOn (Nat.ble b 39) (Bool.casesOn (Nat.ble b 40) ⟨0xf14c44803580244,0x15e03d404328f0,0x8156ce4b0303491,0x41042420866d503⟩ ⟨0x78a622401ac0122,0x80af01ea0219478,0xc0ab65258181a48,0x508212104336a81⟩) (Bool.casesOn (Nat.ble b 38) ⟨0x3c5311200d60091,0x405780f5010ca3c,0xe055b092c0c0d24,0x58410908219b540⟩ ⟨0x1e29889006b0048,0x202bc07a80c651e,0x702ad8496060692,0x4c20848410cdaa0⟩))) (Bool.casesOn (Nat.ble b 33) (Bool.casesOn (Nat.ble b 35) (Bool.casesOn (Nat.ble b 36) ⟨0xf14c4480358024,0x1015e03d402328f,0x38156e24b030349,0x461042420866d50⟩ ⟨0x878a622401ac012,0x880af01ea011947,0x1c0ab51258181a4,0x5308212104336a8⟩) (Bool.casesOn (Nat.ble b 34) ⟨0xc3c5311200d6009,0x4405780f5008ca3,0xe0558892c0c0d2,0x598410908219b54⟩ ⟨0xe1e29889006b004,0x2202bc07a844651,0x702ac449606069,0x4cc20848410cdaa⟩)) (Bool.casesOn (Nat.ble b 31) (Bool.casesOn (Nat.ble b 32) ⟨0xf0f14c448035802,0x91015e03d422328,0x38154224b03034,0x5661042420866d5⟩ ⟨0x7878a622401ac01,0x4880af01ea11194,0x81c0a811258181a,0x5b308212104336a⟩) (Bool.casesOn (Nat.ble b 30) ⟨0x3c3c5311200d600,0x24405780f5488ca,0x40e0540892c0c0d,0x4d98410908219b5⟩ ⟨0x1e1e29889006b00,0x92202bc07aa4465,0xa07028044960606,0x56cc20848410cda⟩))))) (Bool.casesOn (Nat.ble b 14) (Bool.casesOn (Nat.ble b 22) (Bool.casesOn (Nat.ble b 26) (Bool.casesOn (Nat.ble b 28) ⟨0x8f0f14c44803580,0x491015e03d12232,0x5038160224b0303,0x4b661042420866d⟩ (Bool.casesOn (Nat.ble b 27) ⟨0x47878a622401ac0,0xa4880af01e89119,0xa81c09011258181,0x55b308212104336⟩ ⟨0xa3c3c5311200d60,0xd24405780f0488c,0x540e0680892c0c0,0x4ad98410908219b⟩)) (Bool.casesOn (Nat.ble b 24) (Bool.casesOn (Nat.ble b 25) ⟨0x51e1e29889006b0,0x692202bc0782446,0xaa0701404496060,0x556cc20848410cd⟩ ⟨0x28f0f14c4480358,0x3491015e0381223,0xd50382a0224b030,0x4ab661042420866⟩) (Bool.casesOn (Nat.ble b 23) ⟨0x947878a622401ac,0x1a4880af0180911,0x6a81c3501125818,0x455b30821210433⟩ ⟨0xca3c3c5311200d6,0xd2440578080488,0xb540e3a80892c0c,0x42ad98410908219⟩))) (Bool.casesOn (Nat.ble b 18) (Bool.casesOn (Nat.ble b 20) (Bool.casesOn (Nat.ble b 21) ⟨0x651e1e29889006b,0x692202bc000244,0xdaa073d40449606,0x4156cc20848410c⟩ ⟨0x328f0f14c448035,0x3491015e040122,0x6d5039ea0224b03,0x40ab66104242086⟩) (Bool.casesOn (Nat.ble b 19) ⟨0x1947878a622401a,0x81a4880af060091,0x36a81cf50112581,0x4055b3082121043⟩ ⟨0x8ca3c3c5311200d,0xc0d244057830048,0x9b540c7a80892c0,0x502ad9841090821⟩)) (Bool.casesOn (Nat.ble b 16) (Bool.casesOn (Nat.ble b 17) ⟨0x308212104336a81,0xf14c448032055b,0x1015e2c0122328f,0x31ea0224b030349⟩ ⟨0x98410908219b540,0x878a622401d02ad,0x880af1600911947,0x28f5011258181a4⟩) (Bool.casesOn (Nat.ble b 15) ⟨0xcc20848410cdaa0,0xc3c5311200a8156,0x44057ab00488ca3,0x247a80892c0c0d2⟩ ⟨0x661042420866d50,0xe1e2988900140ab,0x2202bf580244651,0x223d40449606069⟩)))) (Bool.casesOn (Nat.ble b 7) (Bool.casesOn (Nat.ble b 11) (Bool.casesOn (Nat.ble b 13) ⟨0xb308212104336a8,0xf0f14c44800a055,0x91015dac0122328,0x311ea0224b03034⟩ (Bool.casesOn (Nat.ble b 12) ⟨0xd98410908219b54,0x7878a622400502a,0x4880acd60091194,0x388f5011258181a⟩ ⟨0x6cc20848410cdaa,0x3c3c53112002815,0x2440546b00488ca,0x3c47a80892c0c0d⟩)) (Bool.casesOn (Nat.ble b 9) (Bool.casesOn (Nat.ble b 10) ⟨0xb661042420866d5,0x1e1e2988900140a,0x922028358024465,0x3e23d4044960606⟩ ⟨0x5b308212104336a,0x8f0f14c44840a05,0x4910141ac012232,0x2f11ea0224b0303⟩) (Bool.casesOn (Nat.ble b 8) ⟨0xad98410908219b5,0x47878a622420502,0xa488080d6009119,0x3788f5011258181⟩ ⟨0x56cc20848410cda,0xa3c3c5311250281,0xd2440406b00488c,0x2bc47a80892c0c0⟩))) (Bool.casesOn (Nat.ble b 3) (Bool.casesOn (Nat.ble b 5) (Bool.casesOn (Nat.ble b 6) ⟨0xab661042420866d,0x51e1e2988928140,0x692200035802446,0x35e23d404496060⟩ ⟨0x55b308212104336,0x28f0f14c44d40a0,0x34910001ac01223,0x2af11ea0224b030⟩) (Bool.casesOn (Nat.ble b 4) ⟨0x2ad98410908219b,0x947878a6222a050,0x1a488200d600911,0x25788f501125818⟩ ⟨0x156cc20848410cd,0xca3c3c531155028,0xd2441006b00488,0x22bc47a80892c0c⟩)) (Bool.casesOn (Nat.ble b 1) (Bool.casesOn (Nat.ble b 2) ⟨0xab661042420866,0x651e1e2988ea814,0x69220803580244,0x215e23d40449606⟩ ⟨0x55b30821210433,0x328f0f14c43540a,0x34912401ac0122,0x20af11ea0224b03⟩) (Bool.casesOn (Nat.ble b 0) ⟨0x2ad98410908219,0x1947878a625aa05,0x81a489200d60091,0x205788f50112581⟩ ⟨0x8156cc20848410c,0x8ca3c3c5316d502,0xc0d2449006b0048,0x202bc47a80892c0⟩))))))

private def rowR4_2 (b : Nat) : M4 :=
  (Bool.casesOn (Nat.ble b 29) (Bool.casesOn (Nat.ble b 44) (Bool.casesOn (Nat.ble b 52) (Bool.casesOn (Nat.ble b 56) (Bool.casesOn (Nat.ble b 58) ⟨0x3491015e23d404,0x6d5038156ca4b03,0x30048a104242086,0x8651e1e29889006⟩ (Bool.casesOn (Nat.ble b 57) ⟨0x81a4880af11ea02,0x36a81c0ab612581,0x180247082121043,0x8328f0f14c44803⟩ ⟨0xc0d24405788f501,0x9b540e055b092c0,0x8c0121841090821,0x91947878a622401⟩)) (Bool.casesOn (Nat.ble b 54) (Bool.casesOn (Nat.ble b 55) ⟨0x60692202bc47a80,0xcdaa0702adc4960,0xc60090c20848410,0x88ca3c3c5311200⟩ ⟨0x303491015e23d40,0x66d5038156a24b0,0x63004a610424208,0x84651e1e2988900⟩) (Bool.casesOn (Nat.ble b 53) ⟨0x181a4880af11ea0,0x336a81c0ab11258,0x318027308212104,0x82328f0f14c4480⟩ ⟨0xc0d24405788f50,0x19b540e0558892c,0x18c011984109082,0x911947878a62240⟩))) (Bool.casesOn (Nat.ble b 48) (Bool.casesOn (Nat.ble b 50) (Bool.casesOn (Nat.ble b 51) ⟨0x60692202bc47a8,0xcdaa0702a84496,0xc600acc2084841,0x888ca3c3c531120⟩ ⟨0x303491015e23d4,0x866d5038150224b,0x63007661042420,0x844651e1e298890⟩) (Bool.casesOn (Nat.ble b 49) ⟨0x8181a4880af11ea,0x4336a81c0a81125,0x31801b30821210,0x922328f0f14c448⟩ ⟨0xc0c0d24405788f5,0x219b540e0500892,0x18c02d98410908,0x8911947878a6224⟩)) (Bool.casesOn (Nat.ble b 46) (Bool.casesOn (Nat.ble b 47) ⟨0x6060692202bc47a,0x10cdaa0702c0449,0xc6016cc208484,0x8488ca3c3c53112⟩ ⟨0xb0303491015e23d,0x866d5038120224,0x6302b66104242,0x8244651e1e29889⟩) (Bool.casesOn (Nat.ble b 45) ⟨0x58181a4880af11e,0x4336a81c0d0112,0x8031815b3082121,0x8122328f0f14c44⟩ ⟨0x2c0c0d24405788f,0x8219b540e028089,0x4018c2ad9841090,0x80911947878a622⟩)))) (Bool.casesOn (Nat.ble b 37) (Bool.casesOn (Nat.ble b 41) (Bool.casesOn (Nat.ble b 43) ⟨0x96060692202bc47,0x410cdaa07054044,0x200c6156cc20848,0x80488ca3c3c5311⟩ (Bool.casesOn (Nat.ble b 42) ⟨0x4b0303491015e23,0x20866d50386a022,0x900630ab6610424,0x80244651e1e2988⟩ ⟨0x258181a4880af11,0x104336a81c75011,0x48031855b308212,0x80122328f0f14c4⟩)) (Bool.casesOn (Nat.ble b 39) (Bool.casesOn (Nat.ble b 40) ⟨0x92c0c0d24405788,0x8219b540e7a808,0x24018c2ad984109,0x800911947878a62⟩ ⟨0x496060692202bc4,0x8410cdaa073d404,0x1200c4156cc2084,0x900488ca3c3c531⟩) (Bool.casesOn (Nat.ble b 38) ⟨0x24b0303491015e2,0x420866d5039ea02,0x8900600ab661042,0x980244651e1e298⟩ ⟨0x1258181a4880af1,0x2104336a818f501,0x448032055b30821,0x8c0122328f0f14c⟩))) (Bool.casesOn (Nat.ble b 33) (Bool.casesOn (Nat.ble b 35) (Bool.casesOn (Nat.ble b 36) ⟨0x4651e1e29889006,0x60692202bc58024,0xcdaa043d4044960,0x58156cc20848410⟩ ⟨0x2328f0f14c44803,0x303491015e2c012,0x66d5001ea0224b0,0x5c0ab6610424208⟩) (Bool.casesOn (Nat.ble b 34) ⟨0x11947878a622401,0x181a4880af56009,0x336a800f5011258,0x4e055b308212104⟩ ⟨0x88ca3c3c5311200,0xc0d244057eb004,0x19b54007a80892c,0x4702ad984109082⟩)) (Bool.casesOn (Nat.ble b 31) (Bool.casesOn (Nat.ble b 32) ⟨0x44651e1e2988900,0x60692202bb5802,0xcdaa203d404496,0x438156cc2084841⟩ ⟨0x22328f0f14c4480,0x3034910159ac01,0x866d5301ea0224b,0x41c0ab661042420⟩) (Bool.casesOn (Nat.ble b 30) ⟨0x911947878a62240,0x8181a4880a8d600,0x4336ab80f501125,0x40e055b30821210⟩ ⟨0x488ca3c3c531120,0xc0c0d2440506b00,0x219b57c07a80892,0x40702ad98410908⟩))))) (Bool.casesOn (Nat.ble b 14) (Bool.casesOn (Nat.ble b 22) (Bool.casesOn (Nat.ble b 26) (Bool.casesOn (Nat.ble b 28) ⟨0x244651e1e298890,0x606069220283580,0x10cda9e03d40449,0x5038156cc208484⟩ (Bool.casesOn (Nat.ble b 27) ⟨0x122328f0f14c448,0xb03034910101ac0,0x866d6f01ea0224,0x481c0ab66104242⟩ ⟨0x911947878a6224,0x58181a488080d60,0x43369780f50112,0x540e055b3082121⟩)) (Bool.casesOn (Nat.ble b 24) (Bool.casesOn (Nat.ble b 25) ⟨0x488ca3c3c53112,0x2c0c0d2440006b0,0x8219b6bc07a8089,0x4a0702ad9841090⟩ ⟨0x244651e1e29889,0x960606922000358,0x410cd95e03d4044,0x55038156cc20848⟩) (Bool.casesOn (Nat.ble b 23) ⟨0x122328f0f14c44,0x4b03034910401ac,0x20866caf01ea022,0x4a81c0ab6610424⟩ ⟨0x911947878a622,0x258181a488200d6,0x1043345780f5011,0x5540e055b308212⟩))) (Bool.casesOn (Nat.ble b 18) (Bool.casesOn (Nat.ble b 20) (Bool.casesOn (Nat.ble b 21) ⟨0x488ca3c3c5311,0x92c0c0d2441006b,0x821982bc07a808,0x5aa0702ad984109⟩ ⟨0x80244651e1e2988,0x496060692248035,0x8410cc15e03d404,0x4d5038156cc2084⟩) (Bool.casesOn (Nat.ble b 19) ⟨0xc0122328f0f14c4,0x24b03034912401a,0x4208640af01ea02,0x56a81c0ab661042⟩ ⟨0x600911947878a62,0x1258181a489200d,0x21043005780f501,0x5b540e055b30821⟩)) (Bool.casesOn (Nat.ble b 16) (Bool.casesOn (Nat.ble b 17) ⟨0xb00488ca3c3c531,0x892c0c0d2409006,0x90821a02bc07a80,0x4daa0702ad98410⟩ ⟨0x580244651e1e298,0x449606069244803,0x48410d015e03d40,0x46d5038156cc208⟩) (Bool.casesOn (Nat.ble b 15) ⟨0xac0122328f0f14c,0x224b03034922401,0x24208480af01ea0,0x536a81c0ab66104⟩ ⟨0xd600911947878a6,0x11258181a491200,0x121040405780f50,0x59b540e055b3082⟩)))) (Bool.casesOn (Nat.ble b 7) (Bool.casesOn (Nat.ble b 11) (Bool.casesOn (Nat.ble b 13) ⟨0x6b00488ca3c3c53,0x892c0c0d208900,0x90822202bc07a8,0x4cdaa0702ad9841⟩ (Bool.casesOn (Nat.ble b 12) ⟨0x3580244651e1e29,0x44960606944480,0x8484111015e03d4,0x466d5038156cc20⟩ ⟨0x1ac0122328f0f14,0x224b03034e2240,0x424208880af01ea,0x4336a81c0ab6610⟩)) (Bool.casesOn (Nat.ble b 9) (Bool.casesOn (Nat.ble b 10) ⟨0xd600911947878a,0x11258181a31120,0x2121064405780f5,0x419b540e055b308⟩ ⟨0x6b00488ca3c3c5,0x80892c0c0d18890,0x1090812202bc07a,0x50cdaa0702ad984⟩) (Bool.casesOn (Nat.ble b 8) ⟨0x3580244651e1e2,0x4044960606cc448,0x8484091015e03d,0x4866d5038156cc2⟩ ⟨0x1ac0122328f0f1,0xa0224b030326224,0x424224880af01e,0x44336a81c0ab661⟩))) (Bool.casesOn (Nat.ble b 3) (Bool.casesOn (Nat.ble b 5) (Bool.casesOn (Nat.ble b 6) ⟨0xd600911947878,0x5011258181d3112,0x82121124405780f,0x4219b540e055b30⟩ ⟨0x6b00488ca3c3c,0xa80892c0c0a9889,0x41090a92202bc07,0x410cdaa0702ad98⟩) (Bool.casesOn (Nat.ble b 4) ⟨0x803580244651e1e,0xd40449606014c44,0x208487491015e03,0x40866d5038156cc⟩ ⟨0x401ac0122328f0f,0xea0224b0300a622,0x104241a4880af01,0x504336a81c0ab66⟩)) (Bool.casesOn (Nat.ble b 1) (Bool.casesOn (Nat.ble b 2) ⟨0x200d60091194787,0xf50112581845311,0x82120d24405780,0x48219b540e055b3⟩ ⟨0x9006b00488ca3c3,0x7a80892c0c62988,0x841090692202bc0,0x4410cdaa0702ad9⟩) (Bool.casesOn (Nat.ble b 0) ⟨0x4803580244651e1,0x3d40449606714c4,0xc208483491015e0,0x420866d5038156c⟩ ⟨0x2401ac0122328f0,0x1ea0224b0378a62,0x6104241a4880af0,0x4104336a81c0ab6⟩))))))

private def rowR4_3 (b : Nat) : M4 :=
  (Bool.casesOn (Nat.ble b 29) (Bool.casesOn (Nat.ble b 44) (Bool.casesOn (Nat.ble b 52) (Bool.casesOn (Nat.ble b 56) (Bool.casesOn (Nat.ble b 58) ⟨0x0,0x0,0xfffffc000000000,0x1ffffffffffffff⟩ (Bool.casesOn (Nat.ble b 57) ⟨0x0,0xffffffffff80000,0x3fffffffff,0x0⟩ ⟨0xfffffffffffffff,0x7ffff,0x0,0x0⟩)) (Bool.casesOn (Nat.ble b 54) (Bool.casesOn (Nat.ble b 55) ⟨0x892c0c0d2440578,0x908219b540c7a80,0x22401b02ad98410,0x8600911947878a6⟩ ⟨0x4496060692202bc,0x48410cdaa023d40,0x11200f8156cc208,0x8300488ca3c3c53⟩) (Bool.casesOn (Nat.ble b 53) ⟨0x224b0303491015e,0x2420866d5011ea0,0x889005c0ab66104,0x9180244651e1e29⟩ ⟨0x11258181a4880af,0x12104336a808f50,0xc44800e055b3082,0x98c0122328f0f14⟩))) (Bool.casesOn (Nat.ble b 48) (Bool.casesOn (Nat.ble b 50) (Bool.casesOn (Nat.ble b 51) ⟨0x892c0c0d244057,0x908219b54447a8,0x622400702ad9841,0x8c600911947878a⟩ ⟨0x4496060692202b,0x848410cdaa623d4,0x31120038156cc20,0x86300488ca3c3c5⟩) (Bool.casesOn (Nat.ble b 49) ⟨0x224b0303491015,0x42420866d5711ea,0x9889001c0ab6610,0x83180244651e1e2⟩ ⟨0x11258181a4880a,0x212104336af88f5,0x4c44800e055b308,0x818c0122328f0f1⟩)) (Bool.casesOn (Nat.ble b 46) (Bool.casesOn (Nat.ble b 47) ⟨0x80892c0c0d24405,0x10908219b53c47a,0xa622420702ad984,0x80c600911947878⟩ ⟨0x404496060692202,0x848410cdade23d,0x531121038156cc2,0x806300488ca3c3c⟩) (Bool.casesOn (Nat.ble b 45) ⟨0xa0224b030349101,0x42420866d2f11e,0x29889281c0ab661,0x803180244651e1e⟩ ⟨0x5011258181a4880,0x8212104336d788f,0x14c44940e055b30,0x8018c0122328f0f⟩)))) (Bool.casesOn (Nat.ble b 37) (Bool.casesOn (Nat.ble b 41) (Bool.casesOn (Nat.ble b 43) ⟨0xa80892c0c0d2440,0x410908219b2bc47,0x8a6226a0702ad98,0x800c60091194787⟩ (Bool.casesOn (Nat.ble b 42) ⟨0xd40449606069220,0x20848410cd95e23,0xc531115038156cc,0x9006300488ca3c3⟩ ⟨0xea0224b03034910,0x10424208668af11,0xe2988aa81c0ab66,0x8803180244651e1⟩)) (Bool.casesOn (Nat.ble b 39) (Bool.casesOn (Nat.ble b 40) ⟨0xf5011258181a488,0x82121043305788,0xf14c47540e055b3,0x84018c0122328f0⟩ ⟨0x7a80892c0c0d244,0x841090821982bc4,0x78a621aa0702ad9,0x9200c6009119478⟩) (Bool.casesOn (Nat.ble b 38) ⟨0x3d4044960606922,0xc20848410c815e2,0x3c5312d5038156c,0x89006300488ca3c⟩ ⟨0x1ea0224b0303491,0x610424208600af1,0x1e298b6a81c0ab6,0x84803180244651e⟩))) (Bool.casesOn (Nat.ble b 33) (Bool.casesOn (Nat.ble b 35) (Bool.casesOn (Nat.ble b 36) ⟨0x8f5011258181a48,0x308212104340578,0xf14c5b540e055b,0x824018c0122328f⟩ ⟨0x47a80892c0c0d24,0x9841090821a02bc,0x878a60daa0702ad,0x91200c600911947⟩) (Bool.casesOn (Nat.ble b 34) ⟨0x23d404496060692,0xcc208484109015e,0xc3c5326d5038156,0x889006300488ca3⟩ ⟨0x11ea0224b030349,0x6610424208080af,0xe1e29b36a81c0ab,0x844803180244651⟩)) (Bool.casesOn (Nat.ble b 31) (Bool.casesOn (Nat.ble b 32) ⟨0x88f5011258181a4,0xb30821210444057,0xf0f14d9b540e055,0x8224018c0122328⟩ ⟨0xc47a80892c0c0d2,0xd9841090822202b,0x7878a4cdaa0702a,0x911200c60091194⟩) (Bool.casesOn (Nat.ble b 30) ⟨0xe23d40449606069,0x6cc208484111015,0x3c3c5066d503815,0x9889006300488ca⟩ ⟨0xf11ea0224b03034,0xb661042420c880a,0x1e1e28336a81c0a,0x8c4480318024465⟩))))) (Bool.casesOn (Nat.ble b 14) (Bool.casesOn (Nat.ble b 22) (Bool.casesOn (Nat.ble b 26) (Bool.casesOn (Nat.ble b 28) ⟨0x788f5011258181a,0x5b3082121024405,0x8f0f1619b540e05,0x86224018c012232⟩ (Bool.casesOn (Nat.ble b 27) ⟨0xbc47a80892c0c0d,0xad9841090812202,0x4787890cdaa0702,0x9311200c6009119⟩ ⟨0x5e23d4044960606,0x56cc20848449101,0xa3c3c4866d50381,0x89889006300488c⟩)) (Bool.casesOn (Nat.ble b 24) (Bool.casesOn (Nat.ble b 25) ⟨0xaf11ea0224b0303,0xab6610424224880,0x51e1e04336a81c0,0x94c448031802446⟩ ⟨0x5788f5011258181,0x55b308212152440,0x28f0f0219b540e0,0x8a6224018c01223⟩) (Bool.casesOn (Nat.ble b 23) ⟨0x2bc47a80892c0c0,0x2ad9841090e9220,0x94787810cdaa070,0x85311200c600911⟩ ⟨0x15e23d404496060,0x156cc2084834910,0xca3c3e0866d5038,0x829889006300488⟩))) (Bool.casesOn (Nat.ble b 18) (Bool.casesOn (Nat.ble b 20) (Bool.casesOn (Nat.ble b 21) ⟨0xaf11ea0224b030,0xab66104241a488,0x651e1d04336a81c,0x914c44803180244⟩ ⟨0x5788f501125818,0x55b3082120d244,0x328f0c8219b540e,0x98a6224018c0122⟩) (Bool.casesOn (Nat.ble b 19) ⟨0x2bc47a80892c0c,0x2ad98410906922,0x194784410cdaa07,0x9c5311200c60091⟩ ⟨0x15e23d40449606,0x8156cc208483491,0x8ca3c020866d503,0x9e2988900630048⟩)) (Bool.casesOn (Nat.ble b 16) (Bool.casesOn (Nat.ble b 17) ⟨0x80af11ea0224b03,0xc0ab66104201a48,0x4651e2104336a81,0x8f14c4480318024⟩ ⟨0x405788f50112581,0xe055b3082140d24,0x2328f108219b540,0x878a6224018c012⟩) (Bool.casesOn (Nat.ble b 15) ⟨0x202bc47a80892c0,0x702ad98410e0692,0x1194788410cdaa0,0x83c5311200c6009⟩ ⟨0x1015e23d4044960,0x38156cc20830349,0x88ca3e420866d50,0x81e298890063004⟩)))) (Bool.casesOn (Nat.ble b 7) (Bool.casesOn (Nat.ble b 11) (Bool.casesOn (Nat.ble b 13) ⟨0x880af11ea0224b0,0x1c0ab66104181a4,0x44651d2104336a8,0x90f14c448031802⟩ (Bool.casesOn (Nat.ble b 12) ⟨0x4405788f5011258,0xe055b30820c0d2,0x22328c908219b54,0x9878a6224018c01⟩ ⟨0x2202bc47a80892c,0x702ad984106069,0x91194448410cdaa,0x9c3c5311200c600⟩)) (Bool.casesOn (Nat.ble b 9) (Bool.casesOn (Nat.ble b 10) ⟨0x91015e23d404496,0x38156cc2083034,0x488ca02420866d5,0x9e1e29889006300⟩ ⟨0x4880af11ea0224b,0x81c0ab66100181a,0x24465212104336a,0x8f0f14c44803180⟩) (Bool.casesOn (Nat.ble b 8) ⟨0x24405788f501125,0x40e055b30840c0d,0x1223290908219b5,0x87878a6224018c0⟩ ⟨0x92202bc47a80892,0xa0702ad98460606,0x91194848410cda,0x83c3c5311200c60⟩))) (Bool.casesOn (Nat.ble b 3) (Bool.casesOn (Nat.ble b 5) (Bool.casesOn (Nat.ble b 6) ⟨0x491015e23d40449,0x5038156cc230303,0x488c842420866d,0x91e1e2988900630⟩ ⟨0xa4880af11ea0224,0xa81c0ab66158181,0x24464212104336,0x88f0f14c4480318⟩) (Bool.casesOn (Nat.ble b 4) ⟨0xd24405788f50112,0x540e055b30ac0c0,0x1223010908219b,0x947878a6224018c⟩ ⟨0x692202bc47a8089,0xaa0702ad9816060,0x911a0848410cd,0x8a3c3c5311200c6⟩)) (Bool.casesOn (Nat.ble b 1) (Bool.casesOn (Nat.ble b 2) ⟨0x3491015e23d4044,0xd5038156cc4b030,0x488d042420866,0x851e1e298890063⟩ ⟨0x1a4880af11ea022,0x6a81c0ab6625818,0x802444821210433,0x928f0f14c448031⟩) (Bool.casesOn (Nat.ble b 0) ⟨0xd24405788f5011,0xb540e055b312c0c,0xc01220410908219,0x9947878a6224018⟩ ⟨0x692202bc47a808,0xdaa0702ad9c9606,0x60091020848410c,0x8ca3c3c5311200c⟩))))))

def rowR4 (blk b : Nat) : M4 :=
  match blk with
  | 0 => rowR4_0 b
  | 1 => rowR4_1 b
  | 2 => rowR4_2 b
  | 3 => rowR4_3 b
  | _ => ⟨0, 0, 0, 0⟩

def compM4 (blk b : Nat) (r : M4) : M4 :=
  M4.casesOn r fun r0 r1 r2 r3 =>
    match blk with
    | 0 => ⟨Nat.xor (Nat.xor mask60 (Nat.shiftLeft 1 b)) r0, Nat.xor mask60 r1, Nat.xor mask60 r2, Nat.xor mask60 r3⟩
    | 1 => ⟨Nat.xor mask60 r0, Nat.xor (Nat.xor mask60 (Nat.shiftLeft 1 b)) r1, Nat.xor mask60 r2, Nat.xor mask60 r3⟩
    | 2 => ⟨Nat.xor mask60 r0, Nat.xor mask60 r1, Nat.xor (Nat.xor mask60 (Nat.shiftLeft 1 b)) r2, Nat.xor mask60 r3⟩
    | _ => ⟨Nat.xor mask60 r0, Nat.xor mask60 r1, Nat.xor mask60 r2, Nat.xor (Nat.xor mask60 (Nat.shiftLeft 1 b)) r3⟩

def rowB4 (blk b : Nat) : M4 :=
  compM4 blk b (rowR4 blk b)

/-! ### Pure-Kernel Bridge Between `rowR4`/`rowB4` and Algebraic `adj240Nat` -/

private def m4Eq (a b : M4) : Bool :=
  (a.b0 == b.b0) && (a.b1 == b.b1) && (a.b2 == b.b2) && (a.b3 == b.b3)

private theorem eq_of_m4Eq (a b : M4) (h : m4Eq a b = true) : a = b := by
  cases a; cases b
  unfold m4Eq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  subst h0 h1 h2 h3; rfl

private def buildWordR (u lo : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => buildWordR u lo k (if adj240Nat u (lo + k) then acc ||| (1 <<< k) else acc)

private theorem buildWordR_testBit (u lo : Nat) : ∀ (n acc v : Nat),
    (buildWordR u lo n acc).testBit v = (if v < n then adj240Nat u (lo + v) || acc.testBit v else acc.testBit v)
  | 0, acc, v => by simp [buildWordR]
  | k + 1, acc, v => by
    simp only [buildWordR]
    rw [buildWordR_testBit u lo k _ v]
    if hlt : v < k then
      have hlt1 : v < k + 1 := by omega
      have hne : v ≠ k := by omega
      simp only [hlt, hlt1, ite_true]
      split
      · rw [Nat.testBit_or, show (1 <<< k).testBit v = decide (v = k) from testBit_one_shl k v]; simp [hne]
      · rfl
    else if heq : v = k then
      subst heq
      have hlt1 : v < v + 1 := Nat.lt_succ_self v
      simp only [hlt, hlt1, ite_false, ite_true]
      cases hadj : adj240Nat u (lo + v)
      · simp
      · simp [Nat.testBit_or, show (1 <<< v).testBit v = decide (v = v) from testBit_one_shl v v]
    else
      have hlt1 : ¬ (v < k + 1) := by omega
      simp only [hlt, hlt1, ite_false]
      split
      · rw [Nat.testBit_or, show (1 <<< k).testBit v = decide (v = k) from testBit_one_shl k v]; simp [heq]
      · rfl

private def buildRowR4 (u : Nat) : M4 :=
  ⟨buildWordR u 0 60 0, buildWordR u 60 60 0, buildWordR u 120 60 0, buildWordR u 180 60 0⟩

private theorem buildRowR4_testBit (u v : Nat) :
    (buildRowR4 u).testBit v = if v < 240 then adj240Nat u v else false := by
  unfold buildRowR4 M4.testBit
  have hmlt : v % 60 < 60 := Nat.mod_lt v (by omega)
  if h0 : v / 60 = 0 then
    rw [h0]; simp only [buildWordR_testBit, hmlt, ite_true, Nat.zero_testBit, Bool.or_false,
      show v < 240 by omega, show 0 + v % 60 = v by omega]
  else if h1 : v / 60 = 1 then
    rw [h1]; simp only [buildWordR_testBit, hmlt, ite_true, Nat.zero_testBit, Bool.or_false,
      show v < 240 by omega, show 60 + v % 60 = v by omega]
  else if h2 : v / 60 = 2 then
    rw [h2]; simp only [buildWordR_testBit, hmlt, ite_true, Nat.zero_testBit, Bool.or_false,
      show v < 240 by omega, show 120 + v % 60 = v by omega]
  else if h3 : v / 60 = 3 then
    rw [h3]; simp only [buildWordR_testBit, hmlt, ite_true, Nat.zero_testBit, Bool.or_false,
      show v < 240 by omega, show 180 + v % 60 = v by omega]
  else
    have hge : ¬ (v < 240) := by omega
    split <;> first | omega | simp [hge]

private def checkRowsR4 : Nat → Nat → Bool
  | _, 0 => true
  | u, cnt + 1 => m4Eq (rowR4 (u / 60) (u % 60)) (buildRowR4 u) && checkRowsR4 (u + 1) cnt

private theorem checkRowsR4_sound : ∀ (u cnt : Nat),
    checkRowsR4 u cnt = true →
    ∀ x : Nat, u ≤ x → x < u + cnt → rowR4 (x / 60) (x % 60) = buildRowR4 x
  | _, 0, _, _, h1, h2 => by omega
  | u, cnt + 1, h, x, h1, h2 => by
    simp only [checkRowsR4, Bool.and_eq_true] at h
    if hx : x = u then subst hx; exact eq_of_m4Eq _ _ h.1
    else exact checkRowsR4_sound (u + 1) cnt h.2 x (by omega) (by omega)

private theorem rowR4_blk0 : checkRowsR4 0 60 = true := by rfl
private theorem rowR4_blk1 : checkRowsR4 60 60 = true := by rfl
private theorem rowR4_blk2 : checkRowsR4 120 60 = true := by rfl
private theorem rowR4_blk3 : checkRowsR4 180 60 = true := by rfl

private theorem rowR4_eq_build (u : Nat) (hu : u < 240) : rowR4 (u / 60) (u % 60) = buildRowR4 u := by
  if h0 : u < 60 then exact checkRowsR4_sound 0 60 rowR4_blk0 u (by omega) h0
  else if h1 : u < 120 then exact checkRowsR4_sound 60 60 rowR4_blk1 u (by omega) h1
  else if h2 : u < 180 then exact checkRowsR4_sound 120 60 rowR4_blk2 u (by omega) h2
  else exact checkRowsR4_sound 180 60 rowR4_blk3 u (by omega) hu

theorem rowR4_testBit (a b w : Nat) (ha : a < 4) (hb : b < 60) :
    (rowR4 a b).testBit w = if w < 240 then adj240Nat (60 * a + b) w else false := by
  let u := 60 * a + b
  have hu : u < 240 := by omega
  have hd : u / 60 = a := by omega
  have hr : u % 60 = b := by omega
  have heq := rowR4_eq_build u hu
  rw [hd, hr] at heq
  rw [heq, buildRowR4_testBit]

private theorem compM4_testBit (a b w : Nat) (r : M4)
    (ha : a < 4) (hb : b < 60) (hirr : r.testBit (60 * a + b) = false) :
    (compM4 a b r).testBit w = if w < 240 ∧ 60 * a + b ≠ w then !r.testBit w else false := by
  cases r with
  | mk r0 r1 r2 r3 =>
    have hmlt : w % 60 < 60 := Nat.mod_lt w (by omega)
    have hself : ∀ (x : Nat) (k : Nat), k < 60 →
        (Nat.xor (Nat.xor mask60 (Nat.shiftLeft 1 b)) x).testBit k =
        (if k = b then x.testBit k else !x.testBit k) := by
      intro x k hk
      change ((mask60 ^^^ Nat.shiftLeft 1 b) ^^^ x).testBit k = _
      rw [Nat.testBit_xor, Nat.testBit_xor, mask60_testBit, testBit_one_shl]
      simp only [hk, decide_true]
      by_cases hkb : k = b <;> simp [hkb]
    have hother : ∀ (x : Nat) (k : Nat), k < 60 →
        (Nat.xor mask60 x).testBit k = !x.testBit k := by
      intro x k hk
      change (mask60 ^^^ x).testBit k = _
      rw [Nat.testBit_xor, mask60_testBit]; simp [hk]
    unfold M4.testBit at hirr ⊢
    have hd_ab : (60 * a + b) / 60 = a := by omega
    have hr_ab : (60 * a + b) % 60 = b := by omega
    rw [hd_ab, hr_ab] at hirr
    if hw0 : w / 60 = 0 then
      have hw : w < 240 := by omega
      rw [hw0]
      match a with
      | 0 =>
        simp only [compM4] at hirr ⊢
        rw [hself r0 (w % 60) hmlt]
        if hwb : w % 60 = b then
          rw [ite_eq_left_of_eq_true _ _ (eq_true hwb), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hwb]
          exact hirr
        else
          rw [ite_eq_right_of_eq_false _ _ (eq_false hwb), ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
      | 1 | 2 | 3 =>
        simp only [compM4]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]; exact hother r0 (w % 60) hmlt
      | _ + 4 => omega
    else if hw1 : w / 60 = 1 then
      have hw : w < 240 := by omega
      rw [hw1]
      match a with
      | 1 =>
        simp only [compM4] at hirr ⊢
        rw [hself r1 (w % 60) hmlt]
        if hwb : w % 60 = b then
          rw [ite_eq_left_of_eq_true _ _ (eq_true hwb), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hwb]
          exact hirr
        else
          rw [ite_eq_right_of_eq_false _ _ (eq_false hwb), ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
      | 0 | 2 | 3 =>
        simp only [compM4]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]; exact hother r1 (w % 60) hmlt
      | _ + 4 => omega
    else if hw2 : w / 60 = 2 then
      have hw : w < 240 := by omega
      rw [hw2]
      match a with
      | 2 =>
        simp only [compM4] at hirr ⊢
        rw [hself r2 (w % 60) hmlt]
        if hwb : w % 60 = b then
          rw [ite_eq_left_of_eq_true _ _ (eq_true hwb), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hwb]
          exact hirr
        else
          rw [ite_eq_right_of_eq_false _ _ (eq_false hwb), ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
      | 0 | 1 | 3 =>
        simp only [compM4]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]; exact hother r2 (w % 60) hmlt
      | _ + 4 => omega
    else if hw3 : w / 60 = 3 then
      have hw : w < 240 := by omega
      rw [hw3]
      match a with
      | 3 =>
        simp only [compM4] at hirr ⊢
        rw [hself r3 (w % 60) hmlt]
        if hwb : w % 60 = b then
          rw [ite_eq_left_of_eq_true _ _ (eq_true hwb), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hwb]
          exact hirr
        else
          rw [ite_eq_right_of_eq_false _ _ (eq_false hwb), ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]
      | 0 | 1 | 2 =>
        simp only [compM4]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hw, by omega⟩)]; exact hother r3 (w % 60) hmlt
      | _ + 4 => omega
    else
      have hnw : ¬ (w < 240) := by omega
      split <;> first | omega | simp only [hnw, false_and, ite_false]

theorem rowB4_testBit (a b w : Nat) (ha : a < 4) (hb : b < 60) :
    (rowB4 a b).testBit w = if w < 240 ∧ 60 * a + b ≠ w then !adj240Nat (60 * a + b) w else false := by
  unfold rowB4
  have hirr : (rowR4 a b).testBit (60 * a + b) = false := by
    rw [rowR4_testBit a b _ ha hb]
    simp [show 60 * a + b < 240 by omega, adj240Nat_irr]
  rw [compM4_testBit a b w (rowR4 a b) ha hb hirr]
  if hw : w < 240 then
    rw [rowR4_testBit a b w ha hb]; simp [hw]
  else
    simp [hw]

theorem rowR4_symm (u w : Nat) (hu : u < 240) (hw : w < 240) :
    (rowR4 (u / 60) (u % 60)).testBit w = (rowR4 (w / 60) (w % 60)).testBit u := by
  rw [rowR4_testBit (u / 60) (u % 60) w (by omega) (Nat.mod_lt u (by omega)),
      rowR4_testBit (w / 60) (w % 60) u (by omega) (Nat.mod_lt w (by omega)),
      show 60 * (u / 60) + u % 60 = u by omega,
      show 60 * (w / 60) + w % 60 = w by omega]
  simp only [hu, hw, ite_true]
  exact adj240Nat_symm u w

theorem rowB4_symm (u w : Nat) (hu : u < 240) (hw : w < 240) :
    (rowB4 (u / 60) (u % 60)).testBit w = (rowB4 (w / 60) (w % 60)).testBit u := by
  rw [rowB4_testBit (u / 60) (u % 60) w (by omega) (Nat.mod_lt u (by omega)),
      rowB4_testBit (w / 60) (w % 60) u (by omega) (Nat.mod_lt w (by omega)),
      show 60 * (u / 60) + u % 60 = u by omega,
      show 60 * (w / 60) + w % 60 = w by omega]
  if huw : u = w then subst huw; simp
  else
    have hwu : w ≠ u := Ne.symm huw
    simp [hu, hw, huw, hwu, adj240Nat_symm u w]

theorem rowB4_nonAdj (a b w : Nat) (ha : a < 4) (hb : b < 60) (h : (rowB4 a b).testBit w = true) :
    60 * a + b ≠ w ∧ (rowR4 a b).testBit w = false := by
  rw [rowB4_testBit a b w ha hb] at h
  split at h
  · next hc =>
    rw [rowR4_testBit a b w ha hb]
    simp [hc.1, show adj240Nat (60 * a + b) w = false by simpa using h, hc.2]
  · cases h

theorem rowR4_nonAdj (a b w : Nat) (ha : a < 4) (hb : b < 60) (h : (rowR4 a b).testBit w = true) :
    60 * a + b ≠ w ∧ (rowB4 a b).testBit w = false := by
  rw [rowR4_testBit a b w ha hb] at h
  split at h
  · next hw =>
    have hne : 60 * a + b ≠ w := by
      intro heq; rw [heq, adj240Nat_irr] at h; cases h
    rw [rowB4_testBit a b w ha hb]
    simp [hw, hne, h]
  · cases h

/-! ### Orbit Masks (`M4`) & Balanced Split Lists for Blue Orbit 1 -/

def maskBaseR_0 : M4 := ⟨0x400000000448000,0x1c0100000400024,0x38100000401c,0x238000004040400⟩
def maskBaseR_3 : M4 := ⟨0x0,0x0,0x4000000000,0x0⟩
def maskBaseR_5 : M4 := ⟨0x0,0x20900100000000,0x200001800004102,0x8004004040082⟩
def maskBaseR_7 : M4 := ⟨0x0,0x0,0x0,0x0⟩
def maskBaseR_10 : M4 := ⟨0x0,0x0,0x300000000000,0x1000086060480⟩
def maskBaseR_11 : M4 := ⟨0x0,0x0,0x0,0x0⟩

def maskBaseB_1 : M4 := ⟨0x1aeb4b5d6002af0,0x8150552fe13d500,0x5f50287f4aa0a81,0xd02bea921e1e125⟩
def maskBaseB_2 : M4 := ⟨0x21818120800ac0,0x146766f9005401,0xdd403a7d9b98a00,0xc02bbb20999904d⟩
def maskBaseB_4 : M4 := ⟨0x0,0x605277650800000,0xc954220adaa9a60,0x9c2a48b69e9e92c⟩
def maskBaseB_6 : M4 := ⟨0x0,0xc0d204007000000,0x4a94185280092c0,0x9c0263b69697964⟩
def maskBaseB_8 : M4 := ⟨0x0,0x0,0x56d410000000000,0x4429bb928181965⟩
def maskBaseB_9 : M4 := ⟨0x0,0x0,0x448020000000000,0x4c012230830304c⟩
def maskBaseB_12 : M4 := ⟨0x0,0x0,0x0,0x800000000000000⟩
def maskBaseB_13 : M4 := ⟨0x0,0x0,0x0,0x0⟩

def vsB1_0 : List (Nat × Nat) := [(3, 14), (3, 8), (3, 0), (2, 56), (2, 52), (2, 50)]
def vsB1_1 : List (Nat × Nat) := [(2, 48), (2, 41), (2, 33), (2, 32), (2, 29), (2, 28), (2, 26), (2, 21)]

end LeapsInBounds.Proofs.Ramsey513
